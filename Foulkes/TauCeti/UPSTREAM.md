# Tau Ceti

[Source](https://github.com/TauCetiProject/TauCeti/tree/eae3d0281f10c1d28b98a69ddeecec5e0144efb2/TauCeti) · [Apache 2.0](LICENSE)

Copyright 2026 The Tau Ceti contributors. Adapted to Lean 4.35.0.

- `Combinatorics/Young/` retains the upstream paths under the local module prefix. `Data/Fin/StrictAnti.lean` retains the spacing estimate used by the hook-length formula.
- `LinearAlgebra/VandermondeLowering.lean` extracts the lowering identity from `LinearAlgebra/Vandermonde`, `LinearAlgebra/Determinant/Basic` and `RingTheory/Polynomial/Pochhammer`.
- `Analysis/Simultaneous.lean` extracts simultaneous diagonalization from `Analysis/Matrix/{Spectrum,LDL,DotProduct}` and `LinearAlgebra/Matrix/DotProduct`. The normalizing congruence omits the triangularity conclusion.
- `Analysis/Bilinear.lean` combines `Analysis/SpecialFunctions/Gaussian/Bilinear` with the diagonal continuity lemma from `Topology/Algebra/Module/BilinearForm`.
- `Analysis/Multivariate.lean` combines `Analysis/Asymptotics/LaplaceMethod/Multivariate` with its auxiliary estimates from `Analysis/Normed/Module/Basic`, `Analysis/SpecialFunctions/{JapaneseBracket/Lp,Pow/Asymptotics,Pow/Bounds}` and `MeasureTheory/Measure/OpenPos`.
