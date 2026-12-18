package solver

import (
	"testing"
)

func TestScaleFloat64(t *testing.T) {
	sizes := []int{0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 100, 1023}
	const factor = 1e-100
	for _, n := range sizes {
		got := make([]float64, n)
		want := make([]float64, n)
		for i := range n {
			v := float64(i+1) * 1e99
			got[i] = v
			want[i] = v * factor
		}
		scaleFloat64(got, factor)
		for i := range n {
			if got[i] != want[i] {
				t.Fatalf("size=%d index=%d: got %g, want %g", n, i, got[i], want[i])
			}
		}
	}
}

func BenchmarkScaleFloat64(b *testing.B) {
	s := make([]float64, 4096)
	for i := range s {
		s[i] = float64(i + 1)
	}
	b.ResetTimer()
	for b.Loop() {
		scaleFloat64(s, 1e-100)
	}
}
