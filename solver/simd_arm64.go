//go:build arm64

package solver

//go:noescape
func scaleFloat64(s []float64, factor float64)
