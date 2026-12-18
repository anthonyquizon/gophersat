package solver

import (
	"os"
	"testing"
)

func verifyProblemModel(t *testing.T, pb *Problem, model []bool) {
	t.Helper()
	if len(model) != pb.NbVars {
		t.Fatalf("model length %d != NbVars %d", len(model), pb.NbVars)
	}
	for _, u := range pb.Units {
		val := model[u.Var()]
		if val != u.IsPositive() {
			t.Fatalf("unit literal %d not satisfied by model", u.Int())
		}
	}
	for idx, c := range pb.Clauses {
		if c.PseudoBoolean() {
			sum := 0
			for i := range c.Len() {
				l := c.Get(i)
				if model[l.Var()] == l.IsPositive() {
					sum += c.Weight(i)
				}
			}
			if sum < c.Cardinality() {
				t.Fatalf("PB clause %d not satisfied: sum=%d < card=%d", idx, sum, c.Cardinality())
			}
			continue
		}
		satCount := 0
		for i := range c.Len() {
			l := c.Get(i)
			if model[l.Var()] == l.IsPositive() {
				satCount++
			}
		}
		if satCount < c.Cardinality() {
			t.Fatalf("clause %d (%s) not satisfied: sat=%d < card=%d", idx, c.CNF(), satCount, c.Cardinality())
		}
	}
}

func TestVerifySatModelsAndUnsatCert(t *testing.T) {
	satFiles := []string{
		"testcnf/25.cnf",
		"testcnf/zebra.cnf",
		"testcnf/8-queens.cnf",
		"testcnf/vmpc_24.cnf",
	}
	for _, path := range satFiles {
		f, err := os.Open(path)
		if err != nil {
			t.Fatalf("open %s: %v", path, err)
		}
		pb, err := ParseCNF(f)
		f.Close()
		if err != nil {
			t.Fatalf("parse %s: %v", path, err)
		}
		s := New(pb)
		if st := s.Solve(); st != Sat {
			t.Fatalf("%s: expected Sat, got %s", path, st)
		}
		verifyProblemModel(t, pb, s.Model())
	}

	// Verify UNSAT certificate emission
	f, err := os.Open("testcnf/8-pigeons.cnf")
	if err != nil {
		t.Fatalf("open 8-pigeons.cnf: %v", err)
	}
	pb, err := ParseCNF(f)
	f.Close()
	if err != nil {
		t.Fatalf("parse 8-pigeons.cnf: %v", err)
	}
	s := New(pb)
	s.Certified = true
	s.CertChan = make(chan string, 1024)
	var certLines []string
	done := make(chan struct{})
	go func() {
		for line := range s.CertChan {
			certLines = append(certLines, line)
		}
		close(done)
	}()
	st := s.Solve()
	close(s.CertChan)
	<-done
	if st != Unsat {
		t.Fatalf("8-pigeons.cnf: expected Unsat, got %s", st)
	}
	if len(certLines) == 0 || certLines[len(certLines)-1] != "0" {
		t.Fatalf("expected non-empty RUP certificate ending in '0', got %d lines", len(certLines))
	}
}
