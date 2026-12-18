/******************************************************************************************[Heap.h]
Copyright (c) 2003-2006, Niklas Een, Niklas Sorensson
Copyright (c) 2007-2010, Niklas Sorensson

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction,
including without limitation the rights to use, copy, modify, merge, publish, distribute,
sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT
NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT
OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
**************************************************************************************************/

package solver

// A heap implementation with support for decrease/increase key. This is
// strongly inspired from Minisat's mtl/Heap.h.

type queue struct {
	activity []float64 // Activity of each variable. This should be the solver's slice, not a copy.
	content  []int32   // Actual content.
	indices  []int32   // Reverse queue, i.e position of each item in content; -1 means absence.
}

func newQueue(activity []float64) queue {
	n := len(activity)
	q := queue{
		activity: activity,
		content:  make([]int32, 0, n),
		indices:  make([]int32, 0, n),
	}
	for i := range n {
		q.insert(int32(i))
	}
	return q
}

// Traversal functions.
func left(i int32) int32   { return i*2 + 1 }
func right(i int32) int32  { return (i + 1) * 2 }
func parent(i int32) int32 { return (i - 1) >> 1 }

func (q *queue) percolateUp(i int32) {
	content := q.content
	indices := q.indices
	activity := q.activity
	x := content[i]
	actX := activity[x]
	for i != 0 {
		p := (i - 1) >> 1
		cp := content[p]
		if actX <= activity[cp] {
			break
		}
		content[i] = cp
		indices[cp] = i
		i = p
	}
	content[i] = x
	indices[x] = i
}

func (q *queue) percolateDown(i int32) {
	content := q.content
	indices := q.indices
	activity := q.activity
	n := int32(len(content))
	x := content[i]
	actX := activity[x]
	for {
		c := i*2 + 1
		if c >= n {
			break
		}
		cc := content[c]
		actC := activity[cc]
		if r := c + 1; r < n {
			cr := content[r]
			if actR := activity[cr]; actR > actC {
				c = r
				cc = cr
				actC = actR
			}
		}
		if actC <= actX {
			break
		}
		content[i] = cc
		indices[cc] = i
		i = c
	}
	content[i] = x
	indices[x] = i
}

func (q *queue) empty() bool { return len(q.content) == 0 }

func (q *queue) contains(n int32) bool {
	return int(n) < len(q.indices) && q.indices[n] >= 0
}

func (q *queue) decrease(n int32) {
	q.percolateUp(q.indices[n])
}

func (q *queue) insert(n int32) {
	for len(q.indices) <= int(n) {
		q.indices = append(q.indices, -1)
	}
	q.indices[n] = int32(len(q.content))
	q.content = append(q.content, n)
	q.percolateUp(q.indices[n])
}

func (q *queue) removeMin() int32 {
	x := q.content[0]
	last := len(q.content) - 1
	first := q.content[last]
	q.content[0] = first
	q.indices[first] = 0
	q.indices[x] = -1
	q.content = q.content[:last]
	if last > 1 {
		q.percolateDown(0)
	}
	return x
}

// Rebuild the heap from scratch, using the elements in 'ns':
func (q *queue) build(ns []int32) {
	for _, v := range q.content {
		q.indices[v] = -1
	}
	q.content = q.content[:0]
	for i, val := range ns {
		q.indices[val] = int32(i)
		q.content = append(q.content, val)
	}
	for i := len(q.content)/2 - 1; i >= 0; i-- {
		q.percolateDown(int32(i))
	}
}
