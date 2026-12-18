package solver

// vmtfLink stores doubly-linked list pointers and a monotonic bump timestamp for a variable.
type vmtfLink struct {
	prev  int32
	next  int32
	stamp uint64
}

// vmtfQueue implements Variable Move-To-Front (VMTF) decision ordering in O(1) per bump.
type vmtfQueue struct {
	links     []vmtfLink
	head      int32
	tail      int32
	search    int32 // Highest-timestamped candidate for the next unassigned variable
	timestamp uint64
}

func newVmtfQueue(nbVars int) vmtfQueue {
	q := vmtfQueue{
		links:  make([]vmtfLink, nbVars),
		head:   -1,
		tail:   -1,
		search: -1,
	}
	for i := range nbVars {
		q.addVar(i)
	}
	return q
}

func (q *vmtfQueue) addVar(v int) {
	for len(q.links) <= v {
		q.links = append(q.links, vmtfLink{prev: -1, next: -1})
	}
	idx := int32(v)
	q.timestamp++
	q.links[idx] = vmtfLink{
		prev:  q.tail,
		next:  -1,
		stamp: q.timestamp,
	}
	if q.tail >= 0 {
		q.links[q.tail].next = idx
	} else {
		q.head = idx
	}
	q.tail = idx
	q.search = idx
}

// bump moves v to the tail (highest priority) in O(1) time.
func (q *vmtfQueue) bump(v Var, model Model) {
	idx := int32(v)
	q.timestamp++
	q.links[idx].stamp = q.timestamp
	if idx == q.tail {
		if model[idx] == 0 {
			q.search = idx
		}
		return
	}
	// Unlink idx from its current position
	prev := q.links[idx].prev
	next := q.links[idx].next
	if prev >= 0 {
		q.links[prev].next = next
	} else {
		q.head = next
	}
	if next >= 0 {
		q.links[next].prev = prev
	}
	// Append idx at tail
	q.links[idx].prev = q.tail
	q.links[idx].next = -1
	if q.tail >= 0 {
		q.links[q.tail].next = idx
	} else {
		q.head = idx
	}
	q.tail = idx
	if model[idx] == 0 {
		q.search = idx
	}
}

// unassign updates the search cursor if v has a newer timestamp than the current cursor.
func (q *vmtfQueue) unassign(v Var) {
	idx := int32(v)
	if q.search < 0 || q.links[idx].stamp > q.links[q.search].stamp {
		q.search = idx
	}
}

// chooseVar returns the highest-priority unassigned variable, or Var(-1) if all are bound.
func (q *vmtfQueue) chooseVar(model Model) Var {
	cur := q.search
	if cur < 0 {
		cur = q.tail
	}
	for cur >= 0 && model[cur] != 0 {
		cur = q.links[cur].prev
	}
	q.search = cur
	if cur < 0 {
		return Var(-1)
	}
	return Var(cur)
}
