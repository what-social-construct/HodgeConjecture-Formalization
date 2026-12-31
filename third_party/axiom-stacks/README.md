# Axiom Stacks proof attribution

Source: <https://github.com/AxiomMath/Stacks>

Pinned revision: `f8e70c5dd04bfabcb423d5e325461f527c85a5d6`.

The following proof adaptations use that revision. Source paths below are
relative to the upstream repository; each adapted file also records its source.

| Project files | Upstream sources |
| --- | --- |
| `CommutativeAlgebra/DeRham/{Differential,Complex}.lean` | `StacksFrontier/RingTheory/DeRham/{Basic,Complex}.lean` (actual differential, uniqueness, square-zero and cochain packaging; base change and quotient descent omitted) |
| `Realization/DeRham/PresheafComplex.lean` | `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DeRhamSectionwise.lean` (selected generator-span and differential-naturality arguments) |
| `SheafCohomology/{CechComplex,Locality,BasisDegreeOne,Basis,FlasqueCechVanishing}.lean` | The selected Čech, local-primitive and basis-vanishing proofs under `StacksFrontier/CategoryTheory/Sites/` and `Topology/Sheaves/Cohomology/`; exact per-file source paths are retained locally |
| `SheafCohomology/{OpenImmersionRestriction,InjectiveRestriction,LinearRestriction}.lean` | `StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/InjectiveSheavesRestrictOnto.lean` and its open-restriction support; the fixed-ring version retains the actual supported-section argument |
| `SheafCohomology/{QuasicoherentBaseChange,StandardOpenCover,RingCechAcyclicity,StandardCoverVanishing,AffineVanishing}.lean` | Selected affine standard-cover and quasi-coherent acyclicity proofs under `StacksFrontier/AlgebraicGeometry/Cohomology/Cech/`, `Scheme/Zariski/` and `RingTheory/`; exact per-file source paths are retained locally |

The paths in the first column are relative to the local HodgeConjecture directory.
The Apache-2.0 license is reproduced in [LICENSE](LICENSE).
