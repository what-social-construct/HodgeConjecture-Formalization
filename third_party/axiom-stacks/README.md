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
| `Geometry/ProjectiveLine.lean`, `Geometry/ProjectiveLineProperties.lean`, `Geometry/ProjectiveLinePoints.lean` | `StacksFrontier/AlgebraicGeometry/Scheme/Glueing/ProjectiveLine{,Integral,FiniteType,Points}.lean` (selected actual gluing, cover, property and point proofs) |
| `Correspondence/PrimeGerm.lean` | `StacksFrontier/AlgebraicGeometry/{ResolutionsAndBounds/IdealSheafStalk,Chow/RationalEquivalence/FlatPullbackPrincipalDivisor}.lean` (affine ideal of the reduced point closure, via [Cycles/IdealStalk.lean](https://github.com/what-social-construct/HodgeConjecture/blob/cd3501fdf1a100e59eb57b2bb77d32f954801288/HodgeConjecture/Cycles/IdealStalk.lean)) |
| `Cycles/ProjectiveLinePrincipalDegree.lean`, `Cycles/ProjectiveLineOrderDictionary.lean` | `StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardDivisor.lean` and `ProjectiveLineDivisorDegree/SpecOrder.lean` (selected rational-function and actual local-order proofs) |
| `Cycles/ProjectiveLineInversionOrder.lean` | `StacksFrontier/AlgebraicGeometry/Chow/ProjectiveLineDivisorDegree/Inversion.lean` (selected rational-function inversion/order proof) |
| `Cycles/ProjectiveLineFunctionField.lean` | `StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/{ProjectiveLineFunctionField,ProjectiveLineInfinity}.lean` (actual chart/function-field comparison and gluing inversion) |

The paths in the first column are relative to the local HodgeConjecture directory.
The Apache-2.0 license is reproduced in [LICENSE](LICENSE).
