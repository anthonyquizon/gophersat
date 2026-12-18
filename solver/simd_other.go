//go:build !arm64

package solver

func scaleFloat64(s []float64, factor float64) {
	for i := range s {
		s[i] *= factor
	}
}
