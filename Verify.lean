module

import all HodgeConjecture
import all Solution
import all HodgeConjecture.LinearAlgebra.VanishingReflection
import all HodgeConjecture.Realization.Betti.ComponentRestriction
import all HodgeConjecture.Realization.CycleResidues
import all HodgeConjecture.Realization.LocalCycleClass
import all HodgeConjecture.Realization.OrientedCycleClass
import all HodgeConjecture.Realization.PointOrientations
import all HodgeConjecture.Realization.GeometricPeriodTests
import all HodgeConjecture.Realization.GeometricCycleFamily
import all HodgeConjecture.Realization.GeometricCycleZeroLift
import all HodgeConjecture.Realization.GeometricComponentPaths
import all HodgeConjecture.Realization.GeometricFilteredComparison
import all HodgeConjecture.Realization.DeRham.AnalyticCoefficientProjection
import all HodgeConjecture.Realization.Betti.AngularCohomology
import all HodgeConjecture.Realization.Betti.AngularVanishing
import all HodgeConjecture.Realization.Betti.ConnectedOverlap
import all HodgeConjecture.Realization.Betti.PointBoundary
import all HodgeConjecture.Realization.Betti.IsolatedPointTrace
import all HodgeConjecture.Realization.Betti.PointLowDegrees
import all HodgeConjecture.Realization.Betti.PointExcision
import all HodgeConjecture.Realization.FinitePointSupports
import all HodgeConjecture.Realization.GeometricPointTrace
import all HodgeConjecture.Realization.GeometricChartData
import all HodgeConjecture.Realization.Betti.ComplexLinearHomotopy
import all HodgeConjecture.Realization.Betti.PuncturedHomotopy
import all HodgeConjecture.Realization.Betti.ChartDerivative
import all HodgeConjecture.Realization.Betti.ChartIndependence
import all HodgeConjecture.Realization.Betti.PuncturedPullback
import all HodgeConjecture.Realization.Betti.PointPullback
import all HodgeConjecture.Realization.Betti.SupportExcision
import all HodgeConjecture.Realization.Betti.ChartPaths
import all HodgeConjecture.Realization.MovingPoint
import all HodgeConjecture.Realization.DivisorComponent
import all HodgeConjecture.Realization.DivisorDegree
import all HodgeConjecture.Realization.PointDegreeDescent
import all HodgeConjecture.Geometry.CurvePencil
import all HodgeConjecture.Geometry.PencilCharts
import all HodgeConjecture.Geometry.PencilGluing
import all HodgeConjecture.Geometry.CurveProjection
import all HodgeConjecture.Geometry.ProjectiveProper
import all HodgeConjecture.Cycles.ClosedPointDegree
import all HodgeConjecture.Cycles.CurveDegree
import all HodgeConjecture.Cycles.FinitePrincipalDivisor
import all HodgeConjecture.Cycles.ProjectiveLinePrincipalDegreeZero
import all HodgeConjecture.Realization.PrincipalDegrees
import all HodgeConjecture.Geometry.Connected.SelectedGrowth
import all HodgeConjecture.Geometry.Connected.SelectionPolynomial
import all HodgeConjecture.Geometry.Connected.Constancy
import all HodgeConjecture.Geometry.Connected.StandardLocal
import all HodgeConjecture.Geometry.Connected.Factors
import all HodgeConjecture.Geometry.Connected.PolynomialGrowth
import all HodgeConjecture.Realization.GeometricConnected
import all HodgeConjecture.LinearAlgebra.RealizationSquare
import all HodgeConjecture.LinearAlgebra.ResidualDetection
import all HodgeConjecture.LinearAlgebra.ProjectedLift
import all HodgeConjecture.LinearAlgebra.ReflectionProjector
import all HodgeConjecture.Realization.GeometricRealizationSquare
import all HodgeConjecture.Realization.Betti.SingularHomologyEvaluation
import all HodgeConjecture.Realization.Betti.Collapse
import all HodgeConjecture.Realization.GeometricCollapse
import all HodgeConjecture.LinearAlgebra.SeparatorDetection
import all HodgeConjecture.LinearAlgebra.RelationDetection
import all HodgeConjecture.LinearAlgebra.RelationSequence
import all HodgeConjecture.LinearAlgebra.SeparatorReflection
import all HodgeConjecture.Realization.FourfoldDetection
import all HodgeConjecture.Realization.FourfoldSupport
import all HodgeConjecture.LinearAlgebra.CollapseObstruction
import all HodgeConjecture.LinearAlgebra.PairingCorrection
import all HodgeConjecture.LinearAlgebra.ProductProjector
import all HodgeConjecture.LinearAlgebra.BoundaryProjector
import all HodgeConjecture.LinearAlgebra.BlowupTransfer
import all HodgeConjecture.LinearAlgebra.TransferReconstruction
import all HodgeConjecture.Realization.CollapseEvaluation
import all HodgeConjecture.Realization.CollapseInvolution
import all HodgeConjecture.Realization.CorrespondenceSquare
import all HodgeConjecture.Realization.FourfoldReconstruction
import all HodgeConjecture.Realization.QuadricContraction
import all HodgeConjecture.Realization.QuadricContinuity
import all HodgeConjecture.Cycles.OpenGrading
import all HodgeConjecture.Cycles.OpenRestrictionSurjectivity
import all HodgeConjecture.Cycles.CoefficientRestriction
import all HodgeConjecture.Cycles.OpenClosedBaseChange
import all HodgeConjecture.Cycles.PrincipalDivisorRestriction
import all HodgeConjecture.Cycles.PrincipalRelationRestriction
import all HodgeConjecture.Cycles.ChowOpenRestriction
import all HodgeConjecture.Cycles.RationalChowOpenRestriction
import all HodgeConjecture.Cycles.PrincipalRelationLifting
import all HodgeConjecture.Cycles.FiniteBoundary
import all HodgeConjecture.Cycles.TopRestriction
import all HodgeConjecture.Correspondence.IncidenceExtension
import all HodgeConjecture.Correspondence.RulingNormalization
import all HodgeConjecture.Correspondence.Composition
import all HodgeConjecture.Correspondence.FiniteCover
import all HodgeConjecture.Correspondence.SignComparison
import all HodgeConjecture.Cycles.GeometricFiberPoints
import all HodgeConjecture.Cycles.DoubleFiber
import all HodgeConjecture.Cycles.GraphPoint
import all HodgeConjecture.Cycles.TopCoordinates
import all HodgeConjecture.Correspondence.GenericSheets
import all HodgeConjecture.Correspondence.CoverConvolution
import all HodgeConjecture.Correspondence.SheetDescent
import all HodgeConjecture.Correspondence.ExchangePushforward
import all HodgeConjecture.Correspondence.GenericIncidence
import all HodgeConjecture.Correspondence.RulingEquations
import all HodgeConjecture.Correspondence.RulingIntersection
import all HodgeConjecture.Correspondence.MovedRuling
import all HodgeConjecture.Correspondence.GraphImage
import all HodgeConjecture.Correspondence.RulingCharts
import all HodgeConjecture.Correspondence.TopMultiplicity
import all HodgeConjecture.Correspondence.RulingImage
import all HodgeConjecture.Correspondence.MovedIncidence
import all HodgeConjecture.Correspondence.IdealOrder
import all HodgeConjecture.Correspondence.PrincipalMove
import all HodgeConjecture.Correspondence.PrimeGerm
import all HodgeConjecture.Correspondence.PrimePush
import all HodgeConjecture.Correspondence.PrimeLines
import all HodgeConjecture.Correspondence.RulingRatio
import all HodgeConjecture.Correspondence.RulingDivisor
import all HodgeConjecture.Correspondence.RulingTranspose
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the compared theorems in independent environments and check the
geometric specialization in the proof environment. -/

open Lean Elab Command

-- The combined dependency and axiom audit visits over 600 declarations.
set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
run_cmd do
  let challenge ← liftIO <| importModules #[{ module := `Challenge }] {}
  let solution ← getEnv
  let criterion := `HodgeConjecture.Specialization.descent
  let bounded := `HodgeConjecture.GeometricHodge.statement_of_bounded_specialization
  let above := `HodgeConjecture.GeometricHodge.at_of_dim_lt
  let vanishing := `HodgeConjecture.GeometricHodge.hodgeClasses_eq_bot_of_dim_lt
  let endpoint := `HodgeConjecture.GeometricHodge.statement_of_specialization
  let injective := `HodgeConjecture.GeometricHodge.Variety.comparison_injective
  let bijective := `HodgeConjecture.GeometricHodge.Variety.comparison_bijective
  let filtered := `HodgeConjecture.GeometricHodge.Variety.comparison_filtration
  let middle := `HodgeConjecture.GeometricHodge.Variety.mem_piece_iff_of_comparison
  let transfer := `HodgeConjecture.GeometricHodge.Variety.at_iff_of_comparison
  let diagonal := `HodgeConjecture.GeometricHodge.represents_piece_of_bounded_specialization
  let signed := `HodgeConjecture.Specialization.aVanishingCycle_mem_ker
  let localCriterion := `HodgeConjecture.GeometricHodge.SpecializationData.toAt
  let normalized := `HodgeConjecture.GeometricHodge.componentCycleZero_normalized
  let reading := `HodgeConjecture.GeometricHodge.readZero_generator
  let zeroMap := `HodgeConjecture.GeometricHodge.componentCycleZero_eq_zero_iff
  let leftInverse := `HodgeConjecture.GeometricHodge.reconstructZero_leftInverse
  let rightInverse := `HodgeConjecture.GeometricHodge.reconstructZero_rightInverse
  let degreeZero := `HodgeConjecture.GeometricHodge.componentCycleZero_bijective
  let signedZero := `HodgeConjecture.GeometricHodge.aVanishingCycle_eq_zero_iff_joined
  let image := `HodgeConjecture.GeometricHodge.mem_range_componentCycleZero_iff
  let paths := `HodgeConjecture.GeometricHodge.at_zero_iff_componentPaths
  let dimZero := `HodgeConjecture.GeometricHodge.componentPaths_zero
  let compareZero := `HodgeConjecture.GeometricHodge.comparison_zero_of_componentPaths
  let positive := `HodgeConjecture.GeometricHodge.statement_iff_of_positive_specialization
  let positivePiece := `HodgeConjecture.GeometricHodge.represents_piece_of_positive_specialization
  let connected := `HodgeConjecture.GeometricHodge.componentPaths_iff_connected
  let reflection := `HodgeConjecture.Specialization.exists_vanishingReflection
  let pieces := `HodgeConjecture.SingularSupports.forget_eq_of_piece_eq
  let boundary := `HodgeConjecture.SingularSupports.exists_residue_iff
  let weighted := `HodgeConjecture.AmbientCycleClass.forget_weightedClass
  let principal := `HodgeConjecture.AmbientCycleClass.hasResidues_iff_killsPrincipal
  let descent := `HodgeConjecture.AmbientCycleClass.hasResidues_iff
  let crossingTest := `HodgeConjecture.AmbientCycleClass.crossingsVanish_iff_injective
  let residues := `HodgeConjecture.AmbientCycleClass.hasComponentResidues_iff
  let removal := `HodgeConjecture.AmbientCycleClass.traceOfRemoval
  let units := `HodgeConjecture.AmbientCycleClass.trace_units
  let kernel := `HodgeConjecture.AmbientCycleClass.ker_away
  let generator := `HodgeConjecture.AmbientCycleClass.ofTraces_fundamentalClass
  let kernelMap := `HodgeConjecture.AmbientCycleClass.ker_away_eq_map
  let lift := `HodgeConjecture.AmbientCycleClass.lift_away
  let singleton := `HodgeConjecture.AmbientCycleClass.complexSupport_singleton_of_degree_zero
  let pointTraces := `HodgeConjecture.AmbientCycleClass.tracesOfPoints
  let emptyCrossings := `HodgeConjecture.AmbientCycleClass.crossings_zero
  let noLower := `HodgeConjecture.AmbientCycleClass.lowerVanishing_zero
  let noCrossings := `HodgeConjecture.AmbientCycleClass.crossingsVanish_zero
  let pointResidues := `HodgeConjecture.GeometricHodge.pointResidues_of_degree
  let points := `HodgeConjecture.GeometricHodge.LocalData.ofPoints
  let crossingBound := `HodgeConjecture.GeometricHodge.LocalData.vanishing
  let support := `HodgeConjecture.GeometricHodge.LocalData.respectsSupports
  let comparison := `HodgeConjecture.GeometricHodge.LocalData.vanishingCycle
  let periods := `HodgeConjecture.GeometricHodge.detect_by_periods
  let span := `HodgeConjecture.GeometricHodge.PeriodTest.hodgeClasses_eq_iSup_ker_away
  let assemble := `HodgeConjecture.GeometricHodge.LocalData.specialization
  let geometric := `HodgeConjecture.GeometricHodge.statement_iff_of_local_data
  let geometricPiece := `HodgeConjecture.GeometricHodge.represents_piece_of_local_data
  let hOne := `HodgeConjecture.SingularMayerVietoris.h1_of_connected_overlap
  let isoBoundary := `HodgeConjecture.AngularCohomology.connecting_isIso
  let realShift := `HodgeConjecture.AngularCohomology.suspend
  let complexShift := `HodgeConjecture.AngularCohomology.complexStep
  let baseSign := `HodgeConjecture.AngularCohomology.coordinate_generator
  let stepSign := `HodgeConjecture.AngularCohomology.coordinate_step
  let angular := `HodgeConjecture.AngularCohomology.coordinate
  let angleBelow := `HodgeConjecture.AngularCohomology.below
  let excision := `HodgeConjecture.SingularSupports.openPointEquiv
  let chartExcision := `HodgeConjecture.SingularSupports.chartEquiv
  let isolated := `HodgeConjecture.SingularSupports.isolatedPointTrace_apply
  let low := `HodgeConjecture.SingularSupports.point_low
  let originMap := `HodgeConjecture.SingularSupports.originBoundary
  let originApply := `HodgeConjecture.SingularSupports.originBoundary_apply
  let originPositive := `HodgeConjecture.SingularSupports.positiveOriginTrace
  let sign := `HodgeConjecture.SingularSupports.positiveOriginTrace_generator
  let origin := `HodgeConjecture.SingularSupports.originTrace
  let originBelow := `HodgeConjecture.SingularSupports.origin_below
  let centered := `HodgeConjecture.SingularSupports.centeredChart
  let localTrace := `HodgeConjecture.SingularSupports.chartTrace
  let localBelow := `HodgeConjecture.SingularSupports.chart_below
  let transition := `HodgeConjecture.SingularSupports.chartTrace_transition
  let finiteLower := `HodgeConjecture.AmbientCycleClass.finite_pointsOver_of_lt_one
  let finiteVanish := `HodgeConjecture.AmbientCycleClass.lowerVanishing_one_of_points
  let tracePoints := `HodgeConjecture.GeometricHodge.Variety.pointTraces
  let pointOne := `HodgeConjecture.GeometricHodge.Variety.pointTraces_unit
  let pointBelow := `HodgeConjecture.GeometricHodge.Variety.point_below
  let lowerOne := `HodgeConjecture.GeometricHodge.Variety.lowerVanishing_one
  let crossOne := `HodgeConjecture.GeometricHodge.Variety.crossingsVanish_one
  let curveTrace := `HodgeConjecture.GeometricHodge.Variety.curveTraceOfRemoval
  let topTraces := `HodgeConjecture.GeometricHodge.Variety.topPointTraces
  let inRange := `HodgeConjecture.GeometricHodge.Variety.tracesInRange
  let topData := `HodgeConjecture.GeometricHodge.ChartData.ofPointDegrees
  let crossBound := `HodgeConjecture.GeometricHodge.ChartData.crossingVanishing
  let chartData := `HodgeConjecture.GeometricHodge.ChartData.toLocalData
  let chartLift := `HodgeConjecture.GeometricHodge.ChartData.lift_away
  let chartStatement := `HodgeConjecture.GeometricHodge.statement_iff_of_chart_data
  let linearPath := `HodgeConjecture.ComplexLinearHomotopy.homotopic_id
  let radius := `HodgeConjecture.DerivativeHomotopy.exists_radius
  let punctured := `HodgeConjecture.DerivativeHomotopy.homotopic
  let derivative := `HodgeConjecture.ChartOrientation.transition_derivative
  let pointOpen := `HodgeConjecture.SingularSupports.pointPull_open
  let pullChart := `HodgeConjecture.SingularSupports.centeredChart_pull
  let pullResidue := `HodgeConjecture.SingularSupports.pointPull_residue
  let pullHomotopy := `HodgeConjecture.SingularSupports.pointPull_eq_of_punctured_homotopy
  let centeredLocal := `HodgeConjecture.ChartOrientation.centeredChart_eq_of_derivative
  let centeredAnalytic := `HodgeConjecture.ChartOrientation.centeredChart_eq
  let traceEq := `HodgeConjecture.SingularSupports.chartTrace_eq
  let scaleOne := `HodgeConjecture.SingularSupports.chartTrace_transition_eq_one
  let intrinsic := `HodgeConjecture.GeometricHodge.Variety.pointTraces_eq_chartTrace
  let supportOpen := `HodgeConjecture.SingularSupports.supportPull_open_bijective
  let supportOnto := `HodgeConjecture.SingularSupports.supportPull_open_surjective
  let supportForget := `HodgeConjecture.SingularSupports.supportPull_forget
  let supportComp := `HodgeConjecture.SingularSupports.supportPull_comp
  let joinedCharts := `HodgeConjecture.ChartPaths.eq_of_joined
  let joinedSlices := `HodgeConjecture.ChartPaths.slices_homotopic
  let graphClass := `HodgeConjecture.SingularSupports.exists_graph_class
  let sliceEq := `HodgeConjecture.SingularSupports.chartPoint_eq_of_joined
  let absolutePoint := `HodgeConjecture.GeometricHodge.Variety.absolutePoint
  let movingPoint := `HodgeConjecture.GeometricHodge.Variety.absolutePoint_eq_of_joined
  let carrierSupport := `HodgeConjecture.GeometricHodge.divisor_support_subset
  let carrierComponent := `HodgeConjecture.GeometricHodge.divisor_component
  let carrierSum := `HodgeConjecture.GeometricHodge.divisor_degree_eq
  let divisorEq := `HodgeConjecture.GeometricHodge.same_on_divisor
  let ofDegree := `HodgeConjecture.GeometricHodge.ChartData.ofDegree
  let principalDegrees := `HodgeConjecture.GeometricHodge.PrincipalDegrees
  let degreeCharts := `HodgeConjecture.GeometricHodge.chartsOfDegrees
  let degreeStatement := `HodgeConjecture.GeometricHodge.statement_of_degrees
  let avoid := `HodgeConjecture.SchemeCycles.form_avoiding_finite
  let pencilAt := `HodgeConjecture.SchemeCycles.curve_pencil_at
  let pencil := `HodgeConjecture.SchemeCycles.curve_pencil
  let overBase := `HodgeConjecture.GeometricHodge.Pencil.coord_over
  let overlap := `HodgeConjecture.GeometricHodge.Pencil.coord_overlap
  let glueCharts := `HodgeConjecture.GeometricHodge.Pencil.glue
  let infinity := `HodgeConjecture.GeometricHodge.Pencil.coord_infinity
  let projMap := `HodgeConjecture.GeometricHodge.Pencil.projection
  let projectiveProper := `HodgeConjecture.GeometricHodge.projectiveSpaceMap_isProper
  let curveProjection := `HodgeConjecture.GeometricHodge.projective_curve_projection
  let dimensionOne := `HodgeConjecture.SchemeCycles.supportDegree_ofLocallyOfFiniteType_eq_iff
  let residueOne := `HodgeConjecture.SchemeCycles.residueFieldDegree_eq_one_of_isClosed
  let sumPreserved := `HodgeConjecture.SchemeCycles.coefficientSum_finitePushforward
  let orderNorm := `HodgeConjecture.SchemeCycles.divisorOrder_norm_eq_sum_fiber
  let principalNorm := `HodgeConjecture.SchemeCycles.finitePushforward_principalDivisor
  let degreeLine := `HodgeConjecture.ProjectiveLineCycles.coefficientSum_principalDivisor_eq_zero
  let finiteCurve := `HodgeConjecture.SchemeCycles.isFinite_of_dominant_proper_curve
  let degreeDominant := `HodgeConjecture.SchemeCycles.principal_degree_of_dominant
  let degreeIntegral := `HodgeConjecture.GeometricHodge.projective_curve_degree
  let degreeAll := `HodgeConjecture.GeometricHodge.principalDegrees
  let positiveSupports := `HodgeConjecture.GeometricHodge.statement_of_positive_supports
  let rootBound := `HodgeConjecture.AnalyticConnected.root_growth
  let lineGrowth := `HodgeConjecture.AnalyticConnected.polynomial_of_growth
  let grid := `HodgeConjecture.AnalyticConnected.polynomial_of_lines
  let evalBound := `HodgeConjecture.AnalyticConnected.eval_growth
  let controlled := `HodgeConjecture.AnalyticConnected.polynomial_of_controlled
  let branches := `HodgeConjecture.AnalyticConnected.selected_differentiable
  let selectionBound := `HodgeConjecture.AnalyticConnected.selected_growth
  let selectionZero := `HodgeConjecture.AnalyticConnected.selected_eq_zero_iff
  let detector := `HodgeConjecture.AnalyticConnected.selected_polynomial
  let avoidCommon := `HodgeConjecture.AnalyticConnected.avoid_common
  let nearby := `HodgeConjecture.AnalyticConnected.eval_near
  let constantRoots := `HodgeConjecture.AnalyticConnected.rootTest
  let factorThrough := `HodgeConjecture.AnalyticConnected.monic_prime_factor
  let evalChart := `HodgeConjecture.AnalyticConnected.eval_presentation
  let chooseRoots := `HodgeConjecture.AnalyticConnected.standard_choice
  let standardLocal := `HodgeConjecture.AnalyticConnected.standard_local
  let localizeTest := `HodgeConjecture.AnalyticConnected.etale_local
  let smoothTest := `HodgeConjecture.AnalyticConnected.local_of_smooth
  let primeThrough := `HodgeConjecture.GeometricHodge.prime_factor_mem
  let gluePaths := `HodgeConjecture.GeometricHodge.componentPaths_of_clopens
  let smoothPaths := `HodgeConjecture.GeometricHodge.componentPaths_of_smooth
  let componentConnected := `HodgeConjecture.GeometricHodge.component_connected
  let vanishOnComponent := `HodgeConjecture.GeometricHodge.aVanishingCycle_on_component
  let bijectiveZero := `HodgeConjecture.GeometricHodge.bijective_zero
  let atZero := `HodgeConjecture.GeometricHodge.at_zero
  let comparisonZero := `HodgeConjecture.GeometricHodge.comparison_zero
  let supportCharts := `HodgeConjecture.GeometricHodge.chartsOfSupports
  let supportStatement := `HodgeConjecture.GeometricHodge.statement_of_supports
  let offDiagonal := `HodgeConjecture.RealizationSquare.commutes_iff_offDiagonal
  let otherSquare := `HodgeConjecture.RealizationSquare.compl
  let projectedImage := `HodgeConjecture.RealizationSquare.map_range
  let fullImage := `HodgeConjecture.RealizationSquare.range_eq_map_iff
  let part := `HodgeConjecture.RealizationSquare.part
  let obstruction := `HodgeConjecture.RealizationSquare.Obstruction
  let obsLift := `HodgeConjecture.RealizationSquare.obstruction_iff_lift
  let obs := `HodgeConjecture.RealizationSquare.obstruction_iff
  let splitCoverage := `HodgeConjecture.RealizationSquare.coverage_iff
  let projectorLift := `HodgeConjecture.RealizationSquare.exists_projected_lift
  let signedProjector := `HodgeConjecture.Specialization.signProjector
  let signIdem := `HodgeConjecture.Specialization.signProjector_idempotent
  let signRange := `HodgeConjecture.Specialization.range_signProjector
  let testSplit := `HodgeConjecture.GeometricHodge.at_iff_obstructions
  let buildSquare := `HodgeConjecture.GeometricHodge.LocalData.exists_supportSquare
  let chosenSquare := `HodgeConjecture.GeometricHodge.LocalData.supportSquare
  let squareCoverage := `HodgeConjecture.GeometricHodge.LocalData.SupportSquare.coverage
  let squareKernel := `HodgeConjecture.GeometricHodge.LocalData.SupportSquare.ker_eq_map
  let squareZero := `HodgeConjecture.GeometricHodge.LocalData.SupportSquare.obstruction_vanishes
  let squareSpan := `HodgeConjecture.GeometricHodge.LocalData.hodgeClasses_eq_iSup_projected
  let witnessed := `HodgeConjecture.GeometricHodge.LocalData.exists_witnessed_difference
  let residualDetect := `HodgeConjecture.Residual.mem_iff_detected
  let residualGrow := `HodgeConjecture.Residual.mem_iff_enlarge
  let residualLift := `HodgeConjecture.Residual.mem_iff_lift_mod
  let selectedLift := `HodgeConjecture.GeometricHodge.LocalData.lift_mod_iff_detected
  let correctLift := `HodgeConjecture.GeometricHodge.LocalData.lift_of_detection
  let evalPair := `HodgeConjecture.SingularHomologyEvaluation.evaluation
  let evalNatural := `HodgeConjecture.SingularHomologyEvaluation.natural
  let evalExt := `HodgeConjecture.SingularHomologyEvaluation.ext
  let evalRep := `HodgeConjecture.SingularHomologyEvaluation.evaluation_represent
  let pushVanish := `HodgeConjecture.Collapse.push_zero_iff
  let collapseDescent := `HodgeConjecture.Collapse.descends_iff
  let separator := `HodgeConjecture.Collapse.separator_iff
  let correction := `HodgeConjecture.Collapse.correction_iff
  let collapseAt := `HodgeConjecture.GeometricHodge.at_iff_cyclic_collapse
  let diffAway := `HodgeConjecture.GeometricHodge.LocalData.difference_mem_ker_away
  let pairWitness := `HodgeConjecture.GeometricHodge.LocalData.pairing_ne_zero_of_homotopy
  let geomCollapse := `HodgeConjecture.GeometricHodge.LocalData.at_of_collapse_and_homotopy
  let vanishingLift := `HodgeConjecture.GeometricHodge.LocalData.lift_mod_iff_vanishing
  let fourUndetected := `HodgeConjecture.Separator.undetected
  let fourMemUndetected := `HodgeConjecture.Separator.mem_undetected
  let fourDetects := `HodgeConjecture.Separator.Detects
  let fourDetectsIff := `HodgeConjecture.Separator.detects_iff
  let fourAllIff := `HodgeConjecture.Separator.all_iff
  let fourRecoveryIff := `HodgeConjecture.Separator.recovery_iff
  let fourRawRelations := `HodgeConjecture.Separator.rawRelations
  let fourMemRawRelationsIff := `HodgeConjecture.Separator.mem_rawRelations_iff
  let fourDetectsIffSplitRelations := `HodgeConjecture.Separator.detects_iff_split_relations
  let fourExistsSeparatorReflection := `HodgeConjecture.Specialization.exists_separatorReflection
  let fourE := `HodgeConjecture.GeometricHodge.Fourfold.E
  let rawReading := `HodgeConjecture.Separator.exists_reading
  let resolvedReading := `HodgeConjecture.Separator.exists_restriction_reading
  let fourSection := `HodgeConjecture.GeometricHodge.Fourfold.Section
  let fourSectionRestrict := `HodgeConjecture.GeometricHodge.Fourfold.Section.restrict
  let fourAmbient := `HodgeConjecture.GeometricHodge.Fourfold.Ambient
  let fourAmbientCl := `HodgeConjecture.GeometricHodge.Fourfold.Ambient.cl
  let fourAmbientClH := `HodgeConjecture.GeometricHodge.Fourfold.Ambient.clH
  let fourSectionH := `HodgeConjecture.GeometricHodge.Fourfold.Section.H
  let fourSectionDivisor := `HodgeConjecture.GeometricHodge.Fourfold.Section.Divisor
  let fourSurface := `HodgeConjecture.GeometricHodge.Fourfold.Surface
  let fourComparison := `HodgeConjecture.GeometricHodge.Fourfold.Comparison
  let fourComparisonClH := `HodgeConjecture.GeometricHodge.Fourfold.Comparison.clH
  let fourComparisonAdjoint := `HodgeConjecture.GeometricHodge.Fourfold.Comparison.adjoint
  let fourComparisonAdjointApply := `HodgeConjecture.GeometricHodge.Fourfold.Comparison.adjoint_apply
  let fourComparisonFormula := `HodgeConjecture.GeometricHodge.Fourfold.Comparison.formula
  let fourComparisonSquare := `HodgeConjecture.GeometricHodge.Fourfold.Comparison.square
  let fourComparisonAnnihilator := `HodgeConjecture.GeometricHodge.Fourfold.Comparison.annihilator
  let fourComparisonExtract := `HodgeConjecture.GeometricHodge.Fourfold.Comparison.extract
  let fourLiftModIff := `HodgeConjecture.GeometricHodge.Fourfold.lift_mod_iff
  let fourLift := `HodgeConjecture.GeometricHodge.Fourfold.lift
  let fourAmbientSquare := `HodgeConjecture.GeometricHodge.Fourfold.Ambient.square
  let fourAmbientGenerator := `HodgeConjecture.GeometricHodge.Fourfold.Ambient.generator
  let fourSectionAllows := `HodgeConjecture.GeometricHodge.Fourfold.Section.allows
  let fourWitnessedDifference := `HodgeConjecture.GeometricHodge.Fourfold.witnessed_difference
  let gtIncludeKernel := `HodgeConjecture.CollapseObstruction.includeKernel
  let gtEvalQuot := `HodgeConjecture.CollapseObstruction.evalQuot
  let gtIncludeKernelInjective := `HodgeConjecture.CollapseObstruction.includeKernel_injective
  let gtRangeIncludeKernel := `HodgeConjecture.CollapseObstruction.range_includeKernel
  let gtEvalQuotSurjective := `HodgeConjecture.CollapseObstruction.evalQuot_surjective
  let gtShortExact := `HodgeConjecture.CollapseObstruction.shortExact
  let gtEvalQuotEqZeroIff := `HodgeConjecture.CollapseObstruction.evalQuot_eq_zero_iff
  let gtRemainder := `HodgeConjecture.CollapseObstruction.remainder
  let gtIncludeKernelRemainder := `HodgeConjecture.CollapseObstruction.includeKernel_remainder
  let gtRemainderEq := `HodgeConjecture.CollapseObstruction.remainder_eq
  let gtRemainderEqZeroIff := `HodgeConjecture.CollapseObstruction.remainder_eq_zero_iff
  let gtCoverageIff := `HodgeConjecture.CollapseObstruction.coverage_iff
  let gtMulVecIff := `HodgeConjecture.PairingCorrection.mulVec_iff
  let gtExistsMulVecIff := `HodgeConjecture.PairingCorrection.exists_mulVec_iff
  let gtAllOnesCounterexample := `HodgeConjecture.PairingCorrection.all_ones_counterexample
  let gtEvaluate := `HodgeConjecture.Collapse.evaluate
  let gtKerEvaluate := `HodgeConjecture.Collapse.ker_evaluate
  let gtObstructionSequence := `HodgeConjecture.Collapse.obstruction_sequence
  let gtFixedIffAnti := `HodgeConjecture.Collapse.fixed_iff_anti
  let gtAtIffCollapse := `HodgeConjecture.GeometricHodge.at_iff_collapse
  let gtTransport := `HodgeConjecture.GeometricHodge.Fourfold.transport
  let gtChosen := `HodgeConjecture.GeometricHodge.Fourfold.chosen
  let gtReconstruct := `HodgeConjecture.GeometricHodge.Fourfold.reconstruct
  let gtProjector := `HodgeConjecture.ProductProjector.projector
  let gtProjectorSmul := `HodgeConjecture.ProductProjector.projector_smul
  let gtProjectorNeg := `HodgeConjecture.ProductProjector.projector_neg
  let gtProjectorIdempotent := `HodgeConjecture.ProductProjector.projector_idempotent
  let gtReflectionSq := `HodgeConjecture.ProductProjector.reflection_sq
  let gtProjectorAction := `HodgeConjecture.ProductProjector.projector_action
  let gtSquare := `HodgeConjecture.ProductProjector.square
  let gtComplementDescends := `HodgeConjecture.ProductProjector.complement_descends
  let gtLiftOfNilpotentDefect := `HodgeConjecture.BoundaryProjector.lift_of_nilpotent_defect
  let gtLiftOfNilpotentKer := `HodgeConjecture.BoundaryProjector.lift_of_nilpotent_ker
  let gtSplitting := `HodgeConjecture.BlowupTransfer.Splitting
  let gtInclSignProj := `HodgeConjecture.BlowupTransfer.incl_sign_proj
  let gtTransferSign := `HodgeConjecture.BlowupTransfer.transfer_sign
  let gtTransferNeg := `HodgeConjecture.BlowupTransfer.transfer_neg
  let gtTransferInverse := `HodgeConjecture.BlowupTransfer.transfer_inverse
  let gtNegOfMem := `HodgeConjecture.BlowupTransfer.neg_of_mem
  let gtMinusEquiv := `HodgeConjecture.BlowupTransfer.minusEquiv
  let gtMinusEquivApply := `HodgeConjecture.BlowupTransfer.minusEquiv_apply
  let gtMinusEquivSymmApply := `HodgeConjecture.BlowupTransfer.minusEquiv_symm_apply
  let gtTransferReconstruct := `HodgeConjecture.BlowupTransfer.reconstruct
  let gtQ := `HodgeConjecture.QuadricContraction.q
  let gtA := `HodgeConjecture.QuadricContraction.A
  let gtC := `HodgeConjecture.QuadricContraction.c
  let gtPath := `HodgeConjecture.QuadricContraction.path
  let gtPathOne := `HodgeConjecture.QuadricContraction.path_one
  let gtPathFixed := `HodgeConjecture.QuadricContraction.path_fixed
  let gtNormQLe := `HodgeConjecture.QuadricContraction.norm_q_le
  let gtScalarIdentity := `HodgeConjecture.QuadricContraction.scalar_identity
  let gtQPath := `HodgeConjecture.QuadricContraction.q_path
  let gtQSmul := `HodgeConjecture.QuadricContraction.q_smul
  let gtASmul := `HodgeConjecture.QuadricContraction.A_smul
  let gtPathSmul := `HodgeConjecture.QuadricContraction.path_smul
  let gtNormPathLe := `HodgeConjecture.QuadricContraction.norm_path_le
  let gtContinuousPath := `HodgeConjecture.QuadricContraction.continuous_path
  let mnGradedOpenRestrictionSurjective := `HodgeConjecture.SchemeCycles.gradedOpenRestriction_surjective
  let mnRationalChowOpenRestriction := `HodgeConjecture.SchemeCycles.rationalChowOpenRestriction
  let mnRationalChowOpenRestrictionSurjective := `HodgeConjecture.SchemeCycles.rationalChowOpenRestriction_surjective
  let mnExistsPrincipalRelationOpenLift := `HodgeConjecture.SchemeCycles.exists_principalRelation_openLift
  let mnPrincipalRelationsMapOpenRestriction := `HodgeConjecture.SchemeCycles.principalRelations_map_openRestriction
  let mnRationalPrincipalRelationsMapOpenRestriction := `HodgeConjecture.SchemeCycles.rationalPrincipalRelations_map_openRestriction
  let mnGradedOpenRestrictionInjective := `HodgeConjecture.SchemeCycles.gradedOpenRestriction_injective
  let mnRationalChowOpenRestrictionBijective := `HodgeConjecture.SchemeCycles.rationalChowOpenRestriction_bijective
  let mnRationalChowOpenEquiv := `HodgeConjecture.SchemeCycles.rationalChowOpenEquiv
  let mnBoundaryLt := `HodgeConjecture.SchemeCycles.FiniteBoundary.boundary_lt
  let mnDegreeLe := `HodgeConjecture.SchemeCycles.FiniteBoundary.degree_le
  let mnGenericMem := `HodgeConjecture.SchemeCycles.FiniteBoundary.generic_mem
  let mnBoundaryCycles := `HodgeConjecture.SchemeCycles.FiniteBoundary.boundary_cycles
  let mnBoundaryChow := `HodgeConjecture.SchemeCycles.FiniteBoundary.boundary_chow
  let mnNoetherianOfFinite := `HodgeConjecture.SchemeCycles.FiniteBoundary.noetherian_of_finite
  let mnSelfProductBoundaryChow := `HodgeConjecture.SchemeCycles.FiniteBoundary.selfProduct_boundary_chow
  let mnRestrictionBijective := `HodgeConjecture.SchemeCycles.FiniteBoundary.restriction_bijective
  let mnRestrictionBijectiveOfDense := `HodgeConjecture.SchemeCycles.FiniteBoundary.restriction_bijective_of_dense
  let mnProductRestrictionBijective := `HodgeConjecture.SchemeCycles.FiniteBoundary.product_restriction_bijective
  let mnFactor := `HodgeConjecture.Incidence.Factor
  let mnFactorProjector := `HodgeConjecture.Incidence.Factor.projector
  let mnFactorNormAssoc := `HodgeConjecture.Incidence.Factor.norm_assoc
  let mnFactorProjectorIdem := `HodgeConjecture.Incidence.Factor.projector_idem
  let mnFactorSource := `HodgeConjecture.Incidence.Factor.source
  let mnFactorTarget := `HodgeConjecture.Incidence.Factor.target
  let mnFactorSummandIso := `HodgeConjecture.Incidence.Factor.summandIso
  let mnFactorMap := `HodgeConjecture.Incidence.Factor.map
  let mnFactorMapProjector := `HodgeConjecture.Incidence.Factor.map_projector
  let mnOfLifts := `HodgeConjecture.Incidence.ofLifts
  let mnExtend := `HodgeConjecture.Incidence.extend
  let mnCompare := `HodgeConjecture.Incidence.compare
  let mnSign := `HodgeConjecture.Incidence.sign
  let mnSignIdem := `HodgeConjecture.Incidence.sign_idem
  let mnSingle := `HodgeConjecture.Incidence.single
  let mnSigned := `HodgeConjecture.Incidence.signed
  let mnSignedPairing := `HodgeConjecture.Incidence.signed_pairing
  let mnOfRulings := `HodgeConjecture.Incidence.ofRulings
  let mnSurface := `HodgeConjecture.Incidence.surface
  let mnSurfaceProjector := `HodgeConjecture.Incidence.surface_projector
  let mnComposition := `HodgeConjecture.Incidence.Composition
  let mnCompositionObject := `HodgeConjecture.Incidence.Composition.Object
  let mnCompositionCompatible := `HodgeConjecture.Incidence.Composition.Compatible
  let mnCompositionRestrict := `HodgeConjecture.Incidence.Composition.restrict
  let mnSide := `HodgeConjecture.Incidence.Side
  let mnPairOver := `HodgeConjecture.Incidence.PairOver
  let mnProjection := `HodgeConjecture.Incidence.PairOver.projection
  let mnDegree := `HodgeConjecture.Incidence.PairOver.degree
  let mnGrading := `HodgeConjecture.Incidence.PairOver.grading
  let mnInclusion := `HodgeConjecture.Incidence.PairOver.inclusion
  let mnGlobal := `HodgeConjecture.Incidence.PairOver.Global
  let mnOverOpen := `HodgeConjecture.Incidence.PairOver.OverOpen
  let mnRestrict := `HodgeConjecture.Incidence.PairOver.restrict
  let mnCoverBijective := `HodgeConjecture.Incidence.PairOver.cover_bijective
  let mnRestrictSurjective := `HodgeConjecture.Incidence.PairOver.restrict_surjective
  let mnExtendFactor := `HodgeConjecture.Incidence.PairOver.extend_factor
  let mnSurfaceExtension := `HodgeConjecture.Incidence.PairOver.surface_extension
  let mnSignExt := `HodgeConjecture.Incidence.sign_ext
  let mnSurfaceEqSign := `HodgeConjecture.Incidence.surface_eq_sign
  let tpMemRangeIff := `HodgeConjecture.SchemeCycles.GeometricFiberPoints.mem_range_iff
  let tpLiesOver := `HodgeConjecture.SchemeCycles.GeometricFiberPoints.lies_over
  let tpCover := `HodgeConjecture.SchemeCycles.DoubleFiber.cover
  let tpEmbedding := `HodgeConjecture.SchemeCycles.GraphPoint.embedding
  let tpFst := `HodgeConjecture.SchemeCycles.GraphPoint.fst
  let tpSnd := `HodgeConjecture.SchemeCycles.GraphPoint.snd
  let tpMemIff := `HodgeConjecture.SchemeCycles.GraphPoint.mem_iff
  let tpTopPointsFinite := `HodgeConjecture.SchemeCycles.TopChow.points_finite
  let tpTopSupportsFinite := `HodgeConjecture.SchemeCycles.TopChow.supports_finite
  let tpTopRelationsEqBot := `HodgeConjecture.SchemeCycles.TopChow.relations_eq_bot
  let tpTopClassEquiv := `HodgeConjecture.SchemeCycles.TopChow.classEquiv
  let tpTopCoordinates := `HodgeConjecture.SchemeCycles.TopChow.coordinates
  let tpTopCoordinatesClass := `HodgeConjecture.SchemeCycles.TopChow.coordinates_class
  let tpTopAtPoint := `HodgeConjecture.SchemeCycles.TopChow.atPoint
  let tpTopAtPointClass := `HodgeConjecture.SchemeCycles.TopChow.atPoint_class
  let tpTopExt := `HodgeConjecture.SchemeCycles.TopChow.ext
  let tpTopReduced := `HodgeConjecture.SchemeCycles.TopChow.reduced
  let tpTopAtPointReduced := `HodgeConjecture.SchemeCycles.TopChow.atPoint_reduced
  let tpSheets := `HodgeConjecture.Incidence.Sheets
  let tpSheetsPair := `HodgeConjecture.Incidence.Sheets.pair
  let tpSheetsSquareMap := `HodgeConjecture.Incidence.Sheets.squareMap
  let tpSheetsPairOver := `HodgeConjecture.Incidence.Sheets.pair_over
  let tpSheetsExhaustive := `HodgeConjecture.Incidence.Sheets.exhaustive
  let tpSheetsMemGraph := `HodgeConjecture.Incidence.Sheets.mem_graph
  let tpRulingCover := `HodgeConjecture.Incidence.RulingCover
  let tpGrading := `HodgeConjecture.Incidence.RulingCover.grading
  let tpChow := `HodgeConjecture.Incidence.RulingCover.Chow
  let tpTop := `HodgeConjecture.Incidence.RulingCover.top
  let tpDegree := `HodgeConjecture.Incidence.RulingCover.degree
  let tpEntry := `HodgeConjecture.Incidence.RulingCover.entry
  let tpExt := `HodgeConjecture.Incidence.RulingCover.ext
  let tpGraph := `HodgeConjecture.Incidence.RulingCover.graph
  let tpDiagonal := `HodgeConjecture.Incidence.RulingCover.diagonal
  let tpExchangeGraph := `HodgeConjecture.Incidence.RulingCover.exchangeGraph
  let tpEntryGraph := `HodgeConjecture.Incidence.RulingCover.entry_graph
  let tpEntryDiagonal := `HodgeConjecture.Incidence.RulingCover.entry_diagonal
  let tpEntryExchange := `HodgeConjecture.Incidence.RulingCover.entry_exchange
  let tpAssemble := `HodgeConjecture.Incidence.RulingCover.assemble
  let tpEntryAssemble := `HodgeConjecture.Incidence.RulingCover.entry_assemble
  let tpSample := `HodgeConjecture.Incidence.RulingCover.sample
  let tpSamplePair := `HodgeConjecture.Incidence.RulingCover.sample_pair
  let tpAlong := `HodgeConjecture.Incidence.RulingCover.along
  let tpAlongOver := `HodgeConjecture.Incidence.RulingCover.along_over
  let tpChangeFirst := `HodgeConjecture.Incidence.RulingCover.changeFirst
  let tpChangeFirstOver := `HodgeConjecture.Incidence.RulingCover.changeFirst_over
  let tpConvolution := `HodgeConjecture.Incidence.RulingCover.convolution
  let tpEntryConvolution := `HodgeConjecture.Incidence.RulingCover.entry_convolution
  let tpEntryExchangeLeft := `HodgeConjecture.Incidence.RulingCover.entry_exchange_left
  let tpDiagonalLeft := `HodgeConjecture.Incidence.RulingCover.diagonal_left
  let tpDiagonalRight := `HodgeConjecture.Incidence.RulingCover.diagonal_right
  let tpAssociative := `HodgeConjecture.Incidence.RulingCover.associative
  let tpProduct := `HodgeConjecture.Incidence.RulingCover.product
  let tpExchangeSquare := `HodgeConjecture.Incidence.RulingCover.exchange_square
  let tpNegative := `HodgeConjecture.Incidence.RulingCover.negative
  let tpPositive := `HodgeConjecture.Incidence.RulingCover.positive
  let tpComplementary := `HodgeConjecture.Incidence.RulingCover.complementary
  let tpConvolutionEq := `HodgeConjecture.Incidence.RulingCover.convolution_eq
  let tpCompatible := `HodgeConjecture.Incidence.RulingCover.Compatible
  let tpRepresents := `HodgeConjecture.Incidence.RulingCover.Represents
  let tpRepresentsCompatible := `HodgeConjecture.Incidence.RulingCover.represents_compatible
  let tpDescentIff := `HodgeConjecture.Incidence.RulingCover.descent_iff
  let tpCompatibleOfExchange := `HodgeConjecture.Incidence.RulingCover.compatible_of_exchange
  let tpDescend := `HodgeConjecture.Incidence.RulingCover.descend
  let tpEntryDescend := `HodgeConjecture.Incidence.RulingCover.entry_descend
  let tpChangeFirstSquare := `HodgeConjecture.Incidence.RulingCover.changeFirst_square
  let tpFirstIso := `HodgeConjecture.Incidence.RulingCover.firstIso
  let tpPushFirst := `HodgeConjecture.Incidence.RulingCover.pushFirst
  let tpExchangePush := `HodgeConjecture.Incidence.RulingCover.exchange_push
  let tpExchangeAction := `HodgeConjecture.Incidence.PairOver.ExchangeAction
  let tpExchangeOfPushforward := `HodgeConjecture.Incidence.PairOver.exchange_of_pushforward
  let tpExchangeLaws := `HodgeConjecture.Incidence.PairOver.exchange_laws
  let tpSurfaceOfGeneric := `HodgeConjecture.Incidence.PairOver.surface_of_generic
  let rmEqCover := `HodgeConjecture.Incidence.RulingEquations.Cover
  let rmEqLine := `HodgeConjecture.Incidence.RulingEquations.Line
  let rmEqSurface := `HodgeConjecture.Incidence.RulingEquations.Surface
  let rmEqX := `HodgeConjecture.Incidence.RulingEquations.x
  let rmEqY := `HodgeConjecture.Incidence.RulingEquations.y
  let rmEqSpecialize := `HodgeConjecture.Incidence.RulingEquations.specialize
  let rmEqSpecializeSurjective := `HodgeConjecture.Incidence.RulingEquations.specialize_surjective
  let rmEqKerSpecialize := `HodgeConjecture.Incidence.RulingEquations.ker_specialize
  let rmEqLeft := `HodgeConjecture.Incidence.RulingEquations.left
  let rmEqRight := `HodgeConjecture.Incidence.RulingEquations.right
  let rmEqZeroSection := `HodgeConjecture.Incidence.RulingEquations.zeroSection
  let rmEqLeftSurjective := `HodgeConjecture.Incidence.RulingEquations.left_surjective
  let rmEqRightSurjective := `HodgeConjecture.Incidence.RulingEquations.right_surjective
  let rmEqZeroSectionSurjective := `HodgeConjecture.Incidence.RulingEquations.zeroSection_surjective
  let rmEqBothLegs := `HodgeConjecture.Incidence.RulingEquations.both_legs
  let rmEqLeftY := `HodgeConjecture.Incidence.RulingEquations.left_y
  let rmEqRightY := `HodgeConjecture.Incidence.RulingEquations.right_y
  let rmEqCoordinateEquations := `HodgeConjecture.Incidence.RulingEquations.coordinate_equations
  let rmEqCoordinateLabels := `HodgeConjecture.Incidence.RulingEquations.coordinate_labels
  let rmEqKerLeft := `HodgeConjecture.Incidence.RulingEquations.ker_left
  let rmEqKerRight := `HodgeConjecture.Incidence.RulingEquations.ker_right
  let rmEqKerZeroSection := `HodgeConjecture.Incidence.RulingEquations.ker_zeroSection
  let rmEqXRegular := `HodgeConjecture.Incidence.RulingEquations.x_regular
  let rmEqLeftYRegular := `HodgeConjecture.Incidence.RulingEquations.left_y_regular
  let rmEqYRegular := `HodgeConjecture.Incidence.RulingEquations.y_regular
  let rmEqRightResolution := `HodgeConjecture.Incidence.RulingEquations.right_resolution
  let rmEqRestrictMultiplication := `HodgeConjecture.Incidence.RulingEquations.restrict_multiplication
  let rmEqRestrictedResolution := `HodgeConjecture.Incidence.RulingEquations.restricted_resolution
  let rmEqKoszul₂ := `HodgeConjecture.Incidence.RulingEquations.koszul₂
  let rmEqKoszul₁ := `HodgeConjecture.Incidence.RulingEquations.koszul₁
  let rmEqKoszulInjective := `HodgeConjecture.Incidence.RulingEquations.koszul_injective
  let rmEqKoszulExact := `HodgeConjecture.Incidence.RulingEquations.koszul_exact
  let rmEqKerIntersection := `HodgeConjecture.Incidence.RulingEquations.ker_intersection
  let rmEqKoszulAugmentation := `HodgeConjecture.Incidence.RulingEquations.koszul_augmentation
  let rmEqKoszulResolution := `HodgeConjecture.Incidence.RulingEquations.koszul_resolution
  let rmPushReduced := `HodgeConjecture.SchemeCycles.TopChow.pushReduced
  let rmPushReducedEq := `HodgeConjecture.SchemeCycles.TopChow.pushReduced_eq
  let rmMemGenericPoints := `HodgeConjecture.SchemeCycles.TopChow.mem_genericPoints
  let rmStalkLength := `HodgeConjecture.SchemeCycles.TopChow.stalk_length
  let rmFundamental := `HodgeConjecture.SchemeCycles.TopChow.fundamental
  let rmFundamentalEq := `HodgeConjecture.SchemeCycles.TopChow.fundamental_eq
  let rmPushReducedVal := `HodgeConjecture.SchemeCycles.TopChow.pushReduced_val
  let rmClosedClass := `HodgeConjecture.SchemeCycles.TopChow.closedClass
  let rmClosedClassTop := `HodgeConjecture.SchemeCycles.TopChow.closedClass_top
  let rmPushReducedExchange := `HodgeConjecture.Incidence.RulingCover.pushReduced_exchange
  let rmBase := `HodgeConjecture.Incidence.MovedRuling.base
  let rmCover := `HodgeConjecture.Incidence.MovedRuling.cover
  let rmLine := `HodgeConjecture.Incidence.MovedRuling.line
  let rmSurface := `HodgeConjecture.Incidence.MovedRuling.surface
  let rmProjection := `HodgeConjecture.Incidence.MovedRuling.projection
  let rmFinite := `HodgeConjecture.Incidence.MovedRuling.finite
  let rmSwap := `HodgeConjecture.Incidence.MovedRuling.swap
  let rmSwapOver := `HodgeConjecture.Incidence.MovedRuling.swap_over
  let rmSwapSquare := `HodgeConjecture.Incidence.MovedRuling.swap_square
  let rmLabel := `HodgeConjecture.Incidence.MovedRuling.label
  let rmMovedLabel := `HodgeConjecture.Incidence.MovedRuling.movedLabel
  let rmFirst := `HodgeConjecture.Incidence.MovedRuling.first
  let rmSecond := `HodgeConjecture.Incidence.MovedRuling.second
  let rmOrigin := `HodgeConjecture.Incidence.MovedRuling.origin
  let rmFirstClosed := `HodgeConjecture.Incidence.MovedRuling.first_closed
  let rmSecondClosed := `HodgeConjecture.Incidence.MovedRuling.second_closed
  let rmOriginLabel := `HodgeConjecture.Incidence.MovedRuling.origin_label
  let rmOriginMoved := `HodgeConjecture.Incidence.MovedRuling.origin_moved
  let rmRingSquare := `HodgeConjecture.Incidence.MovedRuling.ring_square
  let rmSquare := `HodgeConjecture.Incidence.MovedRuling.square
  let rmIntersection := `HodgeConjecture.Incidence.MovedRuling.intersection
  let rmToBase := `HodgeConjecture.Incidence.MovedRuling.toBase
  let rmFirstOver := `HodgeConjecture.Incidence.MovedRuling.first_over
  let rmSecondOver := `HodgeConjecture.Incidence.MovedRuling.second_over
  let rmOuter := `HodgeConjecture.Incidence.MovedRuling.outer
  let rmOuterGraph := `HodgeConjecture.Incidence.MovedRuling.outer_graph
  let rmOuterEq := `HodgeConjecture.Incidence.MovedRuling.outer_eq
  let rmOuterClosed := `HodgeConjecture.Incidence.MovedRuling.outer_closed
  let rmOuterRange := `HodgeConjecture.Incidence.MovedRuling.outer_range
  let rmLastUnit := `HodgeConjecture.Incidence.MovedRuling.last_unit
  let rmChart := `HodgeConjecture.Incidence.MovedRuling.Chart
  let rmChartIdentify := `HodgeConjecture.Incidence.MovedRuling.Chart.identify
  let rmChartIdentifyLeft := `HodgeConjecture.Incidence.MovedRuling.Chart.identify_left
  let rmChartIdentifyRight := `HodgeConjecture.Incidence.MovedRuling.Chart.identify_right
  let rmChartIdentifySource := `HodgeConjecture.Incidence.MovedRuling.Chart.identify_source
  let rmChartIdentifyTarget := `HodgeConjecture.Incidence.MovedRuling.Chart.identify_target
  let rmChartSourceIso := `HodgeConjecture.Incidence.MovedRuling.Chart.source_iso
  let rmChartLabelEq := `HodgeConjecture.Incidence.MovedRuling.Chart.label_eq
  let rmFirstIso := `HodgeConjecture.Incidence.MovedRuling.first_iso
  let rmSecondEq := `HodgeConjecture.Incidence.MovedRuling.second_eq
  let rmCharts := `HodgeConjecture.Incidence.MovedRuling.Charts
  let rmGraphFactor := `HodgeConjecture.Incidence.MovedRuling.graph_factor
  let rmClosed := `HodgeConjecture.Incidence.MovedRuling.closed
  let rmGraphRange := `HodgeConjecture.Incidence.MovedRuling.graph_range
  let rmImageClass := `HodgeConjecture.Incidence.MovedRuling.imageClass
  let rmImageClassEq := `HodgeConjecture.Incidence.MovedRuling.imageClass_eq
  let rmImageExchange := `HodgeConjecture.Incidence.MovedRuling.image_exchange
  let rmReducedOfCover := `HodgeConjecture.Incidence.MovedRuling.reduced_of_cover
  let rmImageRepresentative := `HodgeConjecture.Incidence.MovedRuling.image_representative
  let rmAffineImage := `HodgeConjecture.Incidence.MovedRuling.affine_image
  let rmMiddleLeft := `HodgeConjecture.Incidence.PairOver.middleLeft
  let rmMiddleRight := `HodgeConjecture.Incidence.PairOver.middleRight
  let rmMeeting := `HodgeConjecture.Incidence.PairOver.meeting
  let rmEndpoints := `HodgeConjecture.Incidence.PairOver.endpoints
  let rmMovedProduct := `HodgeConjecture.Incidence.PairOver.movedProduct
  let rmMovedProductEq := `HodgeConjecture.Incidence.PairOver.movedProduct_eq
  let rmOutgoing := `HodgeConjecture.Incidence.PairOver.outgoing
  let rmReturning := `HodgeConjecture.Incidence.PairOver.returning
  let rmSurfaceOfMoved := `HodgeConjecture.Incidence.PairOver.surface_of_moved
  let dvLengthQuotientPrincipalMul := `HodgeConjecture.SchemeCycles.length_quotient_principal_mul
  let dvLocalOrderIdealRatio := `HodgeConjecture.SchemeCycles.localOrder_ideal_ratio
  let dvPrimeGerm := `HodgeConjecture.SchemeCycles.primeGerm
  let dvPrimeGermSelf := `HodgeConjecture.SchemeCycles.primeGerm_self
  let dvPrimeGermEqTop := `HodgeConjecture.SchemeCycles.primeGerm_eq_top
  let dvPrimeGermEq := `HodgeConjecture.SchemeCycles.primeGerm_eq
  let dvPrimeGermLength := `HodgeConjecture.SchemeCycles.primeGerm_length
  let dvPrimeClass := `HodgeConjecture.SchemeCycles.primeClass
  let dvAmbientDivisorRelation := `HodgeConjecture.SchemeCycles.ambient_divisor_relation
  let dvPrimeClassEqOfDivisor := `HodgeConjecture.SchemeCycles.primeClass_eq_of_divisor
  let dvFundamentalIntegral := `HodgeConjecture.SchemeCycles.TopChow.fundamental_integral
  let dvClosedClassEqPrimeClass := `HodgeConjecture.SchemeCycles.TopChow.closedClass_eq_primeClass
  let dvA := `HodgeConjecture.Incidence.RulingEquations.a
  let dvB := `HodgeConjecture.Incidence.RulingEquations.b
  let dvAbEqXy := `HodgeConjecture.Incidence.RulingEquations.ab_eq_xy
  let dvANeZero := `HodgeConjecture.Incidence.RulingEquations.a_ne_zero
  let dvYNeZero := `HodgeConjecture.Incidence.RulingEquations.y_ne_zero
  let dvAtRoot := `HodgeConjecture.Incidence.RulingEquations.atRoot
  let dvAtRootApply := `HodgeConjecture.Incidence.RulingEquations.atRoot_apply
  let dvAtRootSurjective := `HodgeConjecture.Incidence.RulingEquations.atRoot_surjective
  let dvKerAtRoot := `HodgeConjecture.Incidence.RulingEquations.ker_atRoot
  let dvRestrictLeft := `HodgeConjecture.Incidence.RulingEquations.restrictLeft
  let dvRestrictRight := `HodgeConjecture.Incidence.RulingEquations.restrictRight
  let dvRestrictLeftSurjective := `HodgeConjecture.Incidence.RulingEquations.restrictLeft_surjective
  let dvRestrictRightSurjective := `HodgeConjecture.Incidence.RulingEquations.restrictRight_surjective
  let dvRestrictLeftY := `HodgeConjecture.Incidence.RulingEquations.restrictLeft_y
  let dvRestrictRightX := `HodgeConjecture.Incidence.RulingEquations.restrictRight_x
  let dvKerRestrictLeft := `HodgeConjecture.Incidence.RulingEquations.ker_restrictLeft
  let dvKerRestrictRight := `HodgeConjecture.Incidence.RulingEquations.ker_restrictRight
  let dvYNotMemLeftLine := `HodgeConjecture.Incidence.RulingEquations.y_notMem_leftLine
  let dvXNotMemRightLine := `HodgeConjecture.Incidence.RulingEquations.x_notMem_rightLine
  let dvIsPrimeLeftLine := `HodgeConjecture.Incidence.RulingEquations.isPrime_leftLine
  let dvIsPrimeRightLine := `HodgeConjecture.Incidence.RulingEquations.isPrime_rightLine
  let dvIdealIdentity := `HodgeConjecture.Incidence.RulingMove.ideal_identity
  let dvChart := `HodgeConjecture.Incidence.RulingMove.Chart
  let dvChartOfLines := `HodgeConjecture.Incidence.RulingMove.Chart.ofLines
  let dvChartAgree := `HodgeConjecture.Incidence.RulingMove.Chart.Agree
  let dvChartBalanced := `HodgeConjecture.Incidence.RulingMove.Chart.balanced
  let dvChartMemGeneric := `HodgeConjecture.Incidence.RulingMove.Chart.mem_generic
  let dvChartGermNeZero := `HodgeConjecture.Incidence.RulingMove.Chart.germ_ne_zero
  let dvChartRatio := `HodgeConjecture.Incidence.RulingMove.Chart.ratio
  let dvChartRatioGerm := `HodgeConjecture.Incidence.RulingMove.Chart.ratio_germ
  let dvChartRatioEq := `HodgeConjecture.Incidence.RulingMove.Chart.ratio_eq
  let dvOrder := `HodgeConjecture.Incidence.RulingMove.order
  let dvCovers := `HodgeConjecture.Incidence.RulingMove.Covers
  let dvDivisor := `HodgeConjecture.Incidence.RulingMove.divisor
  let dvChow := `HodgeConjecture.Incidence.RulingMove.chow
  let dvClosedClassEq := `HodgeConjecture.Incidence.RulingMove.closedClass_eq
  let dvTransposed := `HodgeConjecture.Incidence.PairOver.transposed
  let dvTransposedBound := `HodgeConjecture.Incidence.PairOver.transposed_bound
  let dvReturningEqTranspose := `HodgeConjecture.Incidence.PairOver.returning_eq_transpose
  let imageStatement := `HodgeConjecture.RealizationSquare.map_range_of_commutes
  let coverageStatement := `HodgeConjecture.RealizationSquare.coverage_iff_of_commutes
  let targets := [offDiagonal, imageStatement, coverageStatement, projectorLift, criterion]
  let raw ← liftIO <| IO.FS.readFile "comparator.json"
  let config ← liftIO <| IO.ofExcept (Json.parse raw)
  let names ← liftIO <| IO.ofExcept (config.getObjValAs? (List String) "theorem_names")
  unless names == targets.map Name.toString do
    throwError "Comparator theorem list differs from the audited statements"
  let ch ← liftIO <| IO.ofExcept (config.getObjValAs? String "challenge_module")
  let sol ← liftIO <| IO.ofExcept (config.getObjValAs? String "solution_module")
  unless ch == "Challenge" && sol == "Solution" do
    throwError "Comparator modules differ from the audited modules"
  -- Import only the public Solution here. The full project environment
  -- used below for proof dependencies could otherwise mask a missing export.
  let proofs ← liftIO <| importModules #[{ module := `Solution }] {}
  for decl in targets do
    let some (.thmInfo expected) := challenge.find? decl
      | throwError "Missing Challenge theorem {decl}"
    let some (.thmInfo actual) := proofs.find? decl
      | throwError "Missing Solution theorem {decl}"
    unless expected.toConstantVal == actual.toConstantVal do
      throwError "The name, universes or type differ for {decl}"
    logInfo m!"PASS statement {decl}"
  -- Inspect the proof terms as well as the types. Both branches must
  -- occur in the bounded proof, and the original theorem must use it.
  let checkUses (decl : Name) (required : List Name) : CommandElabM Unit := do
    let body ← match solution.checked.get.find? decl with
      | some (.thmInfo thm) => pure thm.value
      | some (.defnInfo defn) => pure defn.value
      | _ => throwError "Missing proof or definition of {decl}"
    -- Lean can nest extracted proofs, for example the injectivity proof
    -- inside the bijectivity proof for TopChow.classEquiv. Follow only
    -- auxiliary theorems named under and used by this declaration.
    let mut used := body.getUsedConstants
    let mut next := 0
    while next < used.size do
      let aux := used[next]!
      next := next + 1
      if decl.isPrefixOf aux then
        if let some (.thmInfo thm) := solution.checked.get.find? aux then
          for name in thm.value.getUsedConstants do
            unless used.contains name do used := used.push name
    for dep in required do
      unless used.contains dep do
        throwError "Proof of {decl} no longer uses {dep}"
      logInfo m!"PASS dependency {decl} uses {dep}"
  checkUses criterion [signed]
  checkUses localCriterion [criterion]
  checkUses bounded [localCriterion, above]
  checkUses endpoint [bounded]
  checkUses `HodgeConjecture.AnalyticBettiComparison.complexComparison_injective
    [`HodgeConjecture.SheafCohomology.ScalarRestriction.derivedProjection_comp]
  checkUses `HodgeConjecture.AnalyticBettiComparison.complexComparison_bijective
    [`HodgeConjecture.AnalyticBettiComparison.complexComparison_injective,
     `HodgeConjecture.AnalyticBettiComparison.cochainHolomorphicComparison_isIso]
  checkUses filtered [bijective]
  checkUses middle [injective, filtered]
  checkUses transfer [middle]
  checkUses diagonal [bounded, transfer]
  checkUses reading [normalized]
  checkUses zeroMap [reading]
  checkUses image [leftInverse, reading, `HodgeConjecture.GeometricHodge.readZero_reconstructZero]
  checkUses paths [image, signedZero]
  checkUses compareZero [bijective, `HodgeConjecture.GeometricHodge.finite_betti_zero]
  checkUses positive [paths, dimZero, localCriterion, above]
  checkUses positivePiece [positive, transfer]
  checkUses connected [`HodgeConjecture.TopDimensionalCycleClass.pathStable_of_open]
  checkUses reflection [signed]
  checkUses pieces [`HodgeConjecture.SingularSupports.range_extension_eq_ker_remove,
    `HodgeConjecture.SingularSupports.extension_forget]
  checkUses principal [boundary, weighted]
  checkUses descent [principal, `HodgeConjecture.AmbientCycleClass.killsPrincipal_iff]
  checkUses residues [pieces, boundary, `HodgeConjecture.AmbientCycleClass.weightedClass_matches]
  checkUses removal [`HodgeConjecture.SingularSupports.removalEquiv]
  checkUses generator [residues]
  checkUses kernelMap [kernel, generator]
  checkUses lift [kernel, generator]
  checkUses pointTraces [singleton]
  checkUses noCrossings [noLower]
  checkUses pointResidues [residues, noCrossings, principal]
  checkUses points [pointTraces]
  checkUses crossingBound [noCrossings]
  checkUses support [crossingBound, `HodgeConjecture.GeometricHodge.orientedCycle_support]
  checkUses comparison [reflection, kernel, kernelMap]
  checkUses periods [`HodgeConjecture.PeriodDetection.detect, `HodgeConjecture.GeometricHodge.ker_period]
  checkUses span [kernel, `HodgeConjecture.PeriodDetection.ker_eq_span]
  checkUses imageStatement [projectedImage]
  checkUses coverageStatement [splitCoverage]
  checkUses fullImage [projectedImage]
  checkUses obs [obsLift, projectedImage]
  checkUses splitCoverage [otherSquare, obs]
  checkUses testSplit [splitCoverage]
  checkUses signedProjector [`HodgeConjecture.Specialization.aVanishingCycle]
  checkUses buildSquare [comparison, signIdem, signRange, projectorLift]
  checkUses chosenSquare [buildSquare]
  checkUses squareCoverage [fullImage, kernelMap]
  checkUses squareKernel [squareCoverage]
  checkUses squareZero [obsLift, squareCoverage]
  checkUses squareSpan [span, squareKernel]
  checkUses witnessed [squareSpan, squareCoverage, signRange]
  checkUses residualDetect [`Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  checkUses residualLift [`Submodule.map_iSup]
  checkUses selectedLift [residualLift, residualDetect, squareCoverage, signRange]
  checkUses correctLift [selectedLift]
  checkUses pushVanish [evalNatural, evalExt]
  checkUses collapseDescent [pushVanish, evalNatural, `LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  checkUses separator [pushVanish, evalRep]
  checkUses correction [collapseDescent]
  checkUses collapseAt [collapseDescent, correction]
  checkUses diffAway [`HodgeConjecture.SingularHomotopy.cohomologyPullback_eq_of_homotopy]
  checkUses pairWitness [diffAway, squareKernel, evalNatural, evalExt]
  checkUses geomCollapse [collapseAt, pairWitness]
  checkUses vanishingLift [selectedLift, separator]
  checkUses fourDetectsIff [fourMemUndetected]
  checkUses fourAllIff [fourDetectsIff]
  checkUses fourRecoveryIff [residualDetect]
  checkUses rawReading [fourMemRawRelationsIff]
  checkUses resolvedReading [rawReading]
  checkUses fourSectionRestrict [`HodgeConjecture.SchemeBetti.pullback]
  checkUses fourComparisonFormula [`HodgeConjecture.OpenCycleClass.ext,
    `HodgeConjecture.GeometricHodge.Fourfold.Comparison.projection]
  checkUses fourComparisonSquare [fourComparisonFormula, fourComparisonAdjointApply]
  checkUses fourComparisonAnnihilator [fourComparisonFormula,
    `HodgeConjecture.GeometricHodge.Fourfold.Comparison.lefschetz]
  checkUses fourComparisonExtract [fourComparisonAnnihilator, `HodgeConjecture.OpenCycleClass.ext,
    `HodgeConjecture.GeometricHodge.Fourfold.Comparison.image]
  checkUses fourLiftModIff [residualLift, fourRecoveryIff, fourComparisonAnnihilator]
  checkUses fourLift [fourLiftModIff]
  checkUses fourAmbientGenerator [kernelMap, squareKernel]
  checkUses fourWitnessedDifference [fourComparisonExtract, fourAmbientGenerator,
    fourExistsSeparatorReflection]
  checkUses gtShortExact [gtIncludeKernelInjective, gtRangeIncludeKernel, gtEvalQuotSurjective]
  checkUses gtRemainderEq [gtIncludeKernelInjective, gtIncludeKernelRemainder]
  checkUses gtRemainderEqZeroIff [gtIncludeKernelInjective, gtIncludeKernelRemainder]
  checkUses gtKerEvaluate [collapseDescent]
  checkUses gtObstructionSequence [gtShortExact]
  checkUses gtAtIffCollapse [gtCoverageIff, gtKerEvaluate]
  checkUses gtFixedIffAnti [collapseDescent]
  checkUses gtExistsMulVecIff [gtMulVecIff]
  checkUses gtTransport [fourComparisonSquare,
    `HodgeConjecture.GeometricHodge.Fourfold.Comparison.lefschetz]
  checkUses gtChosen [gtMulVecIff, gtKerEvaluate, gtTransport]
  checkUses gtReconstruct [gtExistsMulVecIff, gtChosen]
  checkUses gtReflectionSq [gtProjectorIdempotent]
  checkUses gtSquare [gtProjectorIdempotent]
  checkUses gtComplementDescends [gtProjectorAction, correction]
  checkUses gtLiftOfNilpotentKer [gtLiftOfNilpotentDefect]
  checkUses gtTransferSign [gtInclSignProj]
  checkUses gtTransferInverse [gtTransferSign, gtTransferNeg]
  checkUses gtMinusEquiv [gtTransferInverse]
  checkUses gtTransferReconstruct [gtTransferSign]
  checkUses gtQPath [gtScalarIdentity]
  checkUses gtContinuousPath [gtNormPathLe]
  checkUses mnRationalChowOpenRestrictionSurjective [mnGradedOpenRestrictionSurjective]
  checkUses mnRationalChowOpenRestrictionBijective [mnGradedOpenRestrictionInjective, mnRationalChowOpenRestrictionSurjective, mnRationalPrincipalRelationsMapOpenRestriction]
  checkUses mnBoundaryChow [mnBoundaryCycles]
  checkUses mnSelfProductBoundaryChow [mnBoundaryChow, mnBoundaryLt]
  checkUses mnRestrictionBijective [mnRationalChowOpenRestrictionBijective, mnGenericMem]
  checkUses mnRestrictionBijectiveOfDense [mnRestrictionBijective, mnBoundaryLt]
  checkUses mnProductRestrictionBijective [mnRestrictionBijectiveOfDense]
  checkUses mnFactorProjectorIdem [mnFactorNormAssoc]
  checkUses mnExtend [mnOfLifts, mnFactorSummandIso]
  checkUses mnCompare [mnFactorSummandIso]
  checkUses mnOfRulings [mnSigned, mnSignedPairing]
  checkUses mnSurface [mnOfRulings]
  checkUses mnCoverBijective [mnProductRestrictionBijective]
  checkUses mnRestrictSurjective [mnRationalChowOpenRestrictionSurjective]
  checkUses mnExtendFactor [mnExtend, mnCoverBijective, mnRestrictSurjective]
  checkUses mnSurfaceExtension [mnCoverBijective, mnSurfaceProjector, mnFactorProjectorIdem, mnFactorSummandIso]
  checkUses mnSurfaceEqSign [mnSignExt, mnSignIdem]
  checkUses tpTopSupportsFinite [tpTopPointsFinite]
  checkUses tpTopClassEquiv [tpTopRelationsEqBot]
  checkUses tpTopCoordinates [tpTopSupportsFinite, tpTopClassEquiv]
  checkUses tpSheetsExhaustive [tpMemRangeIff, tpCover]
  checkUses tpSheetsMemGraph [tpMemIff]
  checkUses tpExt [tpTopExt, tpSheetsExhaustive]
  checkUses tpEntryGraph [tpTopAtPointReduced, tpSheetsMemGraph]
  checkUses tpEntryExchange [tpEntryGraph]
  checkUses tpEntryConvolution [tpEntryAssemble, tpSamplePair]
  checkUses tpEntryExchangeLeft [tpEntryConvolution, tpEntryExchange]
  checkUses tpAssociative [tpEntryConvolution, tpExt]
  checkUses tpProduct [tpEntryConvolution, tpExt]
  checkUses tpExchangeSquare [tpEntryConvolution, tpEntryDiagonal, tpEntryExchange]
  checkUses tpComplementary [tpExchangeSquare, tpDiagonalLeft, tpDiagonalRight]
  checkUses tpDescentIff [tpRepresentsCompatible, tpSheetsExhaustive, tpEntryAssemble, tpExt]
  checkUses tpCompatibleOfExchange [tpSheetsMemGraph]
  checkUses tpDescend [tpDescentIff, tpCompatibleOfExchange]
  checkUses tpPushFirst [`HodgeConjecture.SchemeCycles.finitePushforward]
  checkUses tpExchangePush [tpEntryExchangeLeft, tpTopAtPointClass,
    `HodgeConjecture.SchemeCycles.closedImmersionPushforward_iso_apply]
  checkUses tpExchangeOfPushforward [tpExchangePush, tpEntryExchangeLeft]
  checkUses tpExchangeLaws [tpExt, tpEntryDiagonal, tpEntryExchange]
  checkUses tpSurfaceOfGeneric [tpExchangeLaws, tpExt, mnSurfaceProjector,
    mnFactorProjectorIdem, mnFactorSummandIso]
  checkUses rmEqCoordinateEquations [`QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  checkUses rmEqCoordinateLabels [rmEqLeft, rmEqRight, rmEqZeroSection, `starRingEnd]
  checkUses rmEqKerLeft [rmEqKerSpecialize]
  checkUses rmEqKerRight [rmEqKerSpecialize]
  checkUses rmEqKerZeroSection [rmEqKerSpecialize, rmEqLeftY]
  checkUses rmEqRightResolution [rmEqYRegular, rmEqKerRight, rmEqRightSurjective]
  checkUses rmEqRestrictedResolution [rmEqLeftYRegular, rmEqKerZeroSection, rmEqZeroSectionSurjective]
  checkUses rmEqKoszulExact [rmEqKerLeft, rmEqXRegular, rmEqLeftYRegular]
  checkUses rmEqKerIntersection [rmEqRestrictedResolution, rmEqKerLeft, rmEqLeftSurjective]
  checkUses rmEqKoszulAugmentation [rmEqKerIntersection]
  checkUses rmEqKoszulResolution [rmEqKoszulInjective, rmEqKoszulExact, rmEqKoszulAugmentation]
  checkUses rmRingSquare [rmEqBothLegs, rmEqKerZeroSection, rmEqRightY, rmEqRightSurjective,
    rmEqZeroSectionSurjective]
  checkUses rmSquare [rmRingSquare]
  checkUses rmOuter [rmFirstOver, rmSecondOver]
  checkUses rmOuterGraph [rmOriginLabel, rmOriginMoved]
  checkUses rmOuterEq [rmOuterGraph]
  checkUses rmOuterRange [rmOuterEq, rmOuterGraph]
  checkUses rmChartIdentify [rmSquare]
  checkUses rmChartIdentifySource [rmChartIdentifyLeft, rmOriginLabel]
  checkUses rmChartIdentifyTarget [rmChartIdentifyRight, rmOriginMoved]
  checkUses rmFirstIso [rmChartSourceIso]
  checkUses rmSecondEq [rmChartLabelEq]
  checkUses rmGraphFactor [rmFirstIso, rmSecondEq]
  checkUses rmGraphRange [rmGraphFactor]
  checkUses rmPushReduced [`HodgeConjecture.SchemeCycles.finitePushforward]
  checkUses rmPushReducedEq [tpTopAtPointClass, tpTopAtPointReduced,
    `HodgeConjecture.SchemeCycles.finitePushforward_apply_pointSupport,
    `HodgeConjecture.SchemeCycles.finitePushforwardDegree_of_isClosedImmersion]
  checkUses rmPushReducedExchange [rmPushReducedEq]
  checkUses rmStalkLength [rmMemGenericPoints, `Module.length_eq_one]
  checkUses rmFundamental [`Module.length, tpTopClassEquiv, tpTopCoordinates]
  checkUses rmFundamentalEq [rmStalkLength]
  checkUses rmPushReducedVal [rmFundamentalEq]
  checkUses rmImageClass [rmPushReduced]
  checkUses rmImageClassEq [rmPushReducedEq, rmGraphRange]
  checkUses rmImageExchange [rmPushReducedExchange, rmGraphRange]
  checkUses rmImageRepresentative [rmPushReducedVal]
  checkUses rmAffineImage [rmPushReducedEq, rmOuterRange]
  checkUses rmClosedClass [rmFundamental, `HodgeConjecture.SchemeCycles.finitePushforward]
  checkUses rmClosedClassTop [rmPushReducedVal]
  checkUses rmMovedProduct [rmClosedClass, rmReducedOfCover, rmClosed]
  checkUses rmMovedProductEq [rmClosedClassTop, rmImageExchange]
  checkUses rmOutgoing [rmClosedClass]
  checkUses rmReturning [rmClosedClass]
  checkUses rmSurfaceOfMoved [rmMovedProductEq, tpSurfaceOfGeneric, tpEntryExchange]
  checkUses dvLengthQuotientPrincipalMul [`Module.length_eq_add_of_exact,
    `Ideal.mulQuot_injective, `Ideal.exact_mulQuot_quotOfMul]
  checkUses dvLocalOrderIdealRatio [dvLengthQuotientPrincipalMul,
    `HodgeConjecture.SchemeCycles.localOrder_fraction,
    `HodgeConjecture.SchemeCycles.principalQuotient_length_ne_top]
  checkUses dvPrimeGermSelf [`IsLocalization.AtPrime.map_eq_maximalIdeal]
  checkUses dvPrimeGermEqTop [`Ideal.eq_top_of_isUnit_mem]
  checkUses dvPrimeGermEq [dvPrimeGermSelf, dvPrimeGermEqTop]
  checkUses dvPrimeGermLength [dvPrimeGermEq, `Module.length_eq_one_iff]
  checkUses dvAmbientDivisorRelation [`HodgeConjecture.SchemeCycles.principalDivisor_iso]
  checkUses dvPrimeClassEqOfDivisor [dvAmbientDivisorRelation,
    `HodgeConjecture.SchemeCycles.rationalClassMap_principalRelation,
    `HodgeConjecture.SchemeCycles.cyclesOfDegreeRationalize_single]
  checkUses dvFundamentalIntegral [rmFundamentalEq]
  checkUses dvClosedClassEqPrimeClass [dvFundamentalIntegral,
    `HodgeConjecture.SchemeCycles.finitePushforward_eq_closedImmersionPushforward,
    `HodgeConjecture.SchemeCycles.closedImage_pointSupport]
  checkUses dvAbEqXy [rmEqCoordinateEquations]
  checkUses dvYNeZero [rmEqYRegular]
  checkUses dvRestrictLeftSurjective [dvAtRootSurjective, rmEqLeftSurjective]
  checkUses dvRestrictRightSurjective [dvAtRootSurjective, rmEqRightSurjective]
  checkUses dvKerRestrictLeft [dvKerAtRoot, rmEqKerLeft]
  checkUses dvKerRestrictRight [dvKerAtRoot, rmEqKerRight]
  checkUses dvYNotMemLeftLine [dvKerRestrictLeft, dvRestrictLeftY]
  checkUses dvXNotMemRightLine [dvKerRestrictRight, dvRestrictRightX]
  checkUses dvIsPrimeLeftLine [dvKerRestrictLeft, `RingHom.ker_isPrime]
  checkUses dvIsPrimeRightLine [dvKerRestrictRight, `RingHom.ker_isPrime]
  checkUses dvChartOfLines [dvAbEqXy, dvANeZero, dvYNeZero,
    dvKerRestrictLeft, dvKerRestrictRight]
  checkUses dvChartBalanced [dvIdealIdentity, `Ideal.map_mul]
  checkUses dvChartRatioGerm [`HodgeConjecture.SchemeCycles.sectionToFunctionField_through_stalk]
  checkUses dvChartRatioEq [`TopCat.Presheaf.germ_res_apply, dvChartGermNeZero]
  checkUses dvOrder [dvPrimeGermLength, dvLocalOrderIdealRatio, dvChartBalanced,
    dvChartRatioGerm, `HodgeConjecture.SchemeCycles.divisorPoint_stalkKrullDimLE]
  checkUses dvDivisor [dvOrder, dvChartRatioEq, `HodgeConjecture.SchemeCycles.principalDivisor_apply]
  checkUses dvChow [dvPrimeClassEqOfDivisor, dvDivisor]
  checkUses dvClosedClassEq [dvChow, dvClosedClassEqPrimeClass]
  checkUses dvTransposed [`CategoryTheory.Limits.pullbackSymmetry]
  checkUses dvReturningEqTranspose [dvClosedClassEq, dvTransposedBound]
  checkUses assemble [chosenSquare, squareKernel, periods]
  checkUses geometric [assemble, positive, connected]
  checkUses geometricPiece [geometric, transfer]
  checkUses hOne [`HodgeConjecture.SingularMayerVietoris.difference_surjective_of_connected_overlap]
  checkUses realShift [isoBoundary, `HodgeConjecture.PuncturedProduct.overlap]
  checkUses complexShift [realShift, `HodgeConjecture.ComplexCoordinates.stepPunctured]
  checkUses baseSign [`HodgeConjecture.CircleOrientedPairing.loopPairing_coverGenerator]
  checkUses angleBelow [realShift, complexShift]
  checkUses excision [`HodgeConjecture.RelativeExcision.excisionIso]
  checkUses chartExcision [excision, `HodgeConjecture.SingularSupports.homeoPointEquiv]
  checkUses low [`HodgeConjecture.SingularSupports.supported_low]
  checkUses originPositive [originMap, angular]
  checkUses sign [`HodgeConjecture.SingularSupports.positiveOriginTrace_circle,
    `HodgeConjecture.CircleOrientedPairing.loopPairing_coverGenerator]
  checkUses origin [originPositive, `HodgeConjecture.SingularSupports.isolatedPointTrace]
  checkUses originBelow [low, angleBelow, originMap]
  checkUses centered [chartExcision]
  checkUses localTrace [centered, origin]
  checkUses localBelow [centered, originBelow]
  checkUses finiteVanish [finiteLower, `HodgeConjecture.SingularSupports.coprod_extension_bijective]
  checkUses tracePoints [localTrace]
  checkUses pointBelow [localBelow]
  checkUses lowerOne [pointBelow, finiteVanish]
  checkUses crossOne [lowerOne]
  checkUses curveTrace [removal, lowerOne]
  checkUses topTraces [tracePoints]
  checkUses inRange [topTraces, pointTraces]
  checkUses topData [pointResidues, topTraces]
  checkUses crossBound [crossOne]
  checkUses chartData [inRange, crossBound]
  checkUses chartLift [lift, chartData]
  checkUses chartStatement [chartData, geometric]
  checkUses punctured [linearPath]
  checkUses derivative [`ModelWithCorners.isInvertible_fderivWithin_extendCoordChange]
  checkUses pullResidue [`HodgeConjecture.RelativeCochains.connecting_subtype_naturality]
  checkUses pullHomotopy [originMap, pullResidue,
    `HodgeConjecture.SingularHomotopy.cohomologyPullback_eq_of_homotopic]
  checkUses centeredLocal [radius, punctured, pullHomotopy, pullChart,
    `HodgeConjecture.SingularSupports.pointPull_open_injective]
  checkUses centeredAnalytic [centeredLocal, derivative]
  checkUses traceEq [centeredAnalytic]
  checkUses scaleOne [traceEq]
  checkUses intrinsic [traceEq]
  checkUses supportOnto [supportOpen]
  checkUses graphClass [supportOnto, supportComp, pullChart,
    `HodgeConjecture.SingularSupports.pointPull_open_injective]
  checkUses sliceEq [graphClass, supportForget, joinedSlices,
    `HodgeConjecture.SingularHomotopy.cohomologyPullback_eq_of_homotopic]
  checkUses movingPoint [joinedCharts, intrinsic, sliceEq]
  checkUses carrierComponent [carrierSupport]
  checkUses divisorEq [carrierComponent, movingPoint]
  checkUses ofDegree [topData, divisorEq]
  checkUses degreeCharts [connected, carrierSum, ofDegree]
  checkUses degreeStatement [chartStatement]
  checkUses pencilAt [avoid, `HodgeConjecture.SchemeCycles.finite_of_curve_closed_notMem_genericPoint]
  checkUses pencil [pencilAt]
  checkUses overlap [`HodgeConjecture.ProjectiveLineProper.param_inv]
  checkUses projMap [overBase, overlap, glueCharts, infinity]
  checkUses curveProjection [pencil, projMap, projectiveProper]
  checkUses sumPreserved [residueOne, `HodgeConjecture.SchemeCycles.finitePushforwardDegree_eq_residueFieldDegree]
  checkUses principalNorm [orderNorm]
  checkUses degreeDominant [finiteCurve, sumPreserved, principalNorm, degreeLine]
  checkUses degreeIntegral [curveProjection, degreeDominant]
  checkUses degreeAll [dimensionOne, degreeIntegral]
  checkUses positiveSupports [degreeStatement, degreeAll]
  checkUses controlled [evalBound]
  checkUses selectionBound [rootBound]
  checkUses detector [branches, selectionBound, controlled]
  checkUses constantRoots [avoidCommon, detector, selectionZero]
  checkUses factorThrough [primeThrough]
  checkUses standardLocal [factorThrough, evalChart, chooseRoots]
  checkUses smoothPaths [gluePaths, smoothTest, localizeTest, standardLocal, constantRoots]
  checkUses componentConnected [connected, smoothPaths]
  checkUses vanishOnComponent [signedZero, smoothPaths]
  checkUses bijectiveZero [degreeZero, smoothPaths]
  checkUses atZero [`HodgeConjecture.GeometricHodge.at_zero_of_componentPaths, smoothPaths]
  checkUses comparisonZero [compareZero, smoothPaths]
  checkUses supportCharts [degreeCharts, componentConnected, degreeAll]
  checkUses supportStatement [positiveSupports, componentConnected]
  for decl in targets ++ [signed, localCriterion, vanishing, above, bounded, endpoint,
      injective, bijective, filtered, middle, transfer, diagonal, normalized, reading,
      zeroMap, leftInverse, rightInverse, degreeZero, signedZero, image, paths, dimZero,
      compareZero, positive, positivePiece, connected, reflection, pieces, boundary, weighted,
      principal, descent, crossingTest, residues, removal, units, kernel, generator, kernelMap,
      lift, singleton, pointTraces, emptyCrossings, noLower, noCrossings, pointResidues, points,
      crossingBound, support, comparison, periods, span, assemble, geometric, geometricPiece,
      hOne, isoBoundary, realShift, complexShift, baseSign, stepSign, angular, angleBelow,
      excision, chartExcision, isolated, low, originMap, originApply, originPositive, sign,
      origin, originBelow, centered, localTrace, localBelow, transition, finiteLower,
      finiteVanish, tracePoints, pointOne, pointBelow, lowerOne, crossOne, curveTrace,
      topTraces, inRange, topData, crossBound, chartData, chartLift, chartStatement,
      linearPath, radius, punctured, derivative, pointOpen, pullChart, pullResidue,
      pullHomotopy, centeredLocal, centeredAnalytic, traceEq, scaleOne, intrinsic,
      supportOpen, supportOnto, supportForget, supportComp, joinedCharts, joinedSlices,
      graphClass, sliceEq, absolutePoint, movingPoint, carrierSupport, carrierComponent,
      carrierSum, divisorEq, ofDegree, principalDegrees, degreeCharts, degreeStatement,
      avoid, pencilAt, pencil, overBase, overlap, glueCharts, infinity, projMap,
      projectiveProper, curveProjection, dimensionOne, residueOne, sumPreserved,
      orderNorm, principalNorm, degreeLine, finiteCurve, degreeDominant, degreeIntegral,
      degreeAll, positiveSupports, rootBound, lineGrowth, grid, evalBound, controlled,
      branches, selectionBound, selectionZero, detector, avoidCommon, nearby, constantRoots,
      primeThrough, factorThrough, evalChart, chooseRoots, standardLocal, localizeTest,
      smoothTest, gluePaths, smoothPaths, componentConnected, vanishOnComponent, bijectiveZero,
      atZero, comparisonZero, supportCharts, supportStatement,
      evalPair, evalNatural, evalExt, evalRep, pushVanish, collapseDescent, separator, correction,
      collapseAt, diffAway, pairWitness, geomCollapse, vanishingLift,
      rawReading, resolvedReading,
      fourUndetected, fourMemUndetected, fourDetects,
      fourDetectsIff, fourAllIff, fourRecoveryIff,
      fourRawRelations, fourMemRawRelationsIff, fourDetectsIffSplitRelations,
      fourExistsSeparatorReflection, fourE, fourSection,
      fourSectionRestrict, fourAmbient, fourAmbientCl,
      fourAmbientClH, fourSectionH, fourSectionDivisor,
      fourSurface, fourComparison, fourComparisonClH,
      fourComparisonAdjoint, fourComparisonAdjointApply, fourComparisonFormula,
      fourComparisonSquare, fourComparisonAnnihilator, fourComparisonExtract,
      fourLiftModIff, fourLift, fourAmbientSquare,
      fourAmbientGenerator, fourSectionAllows, fourWitnessedDifference,
      gtIncludeKernel, gtEvalQuot, gtIncludeKernelInjective,
      gtRangeIncludeKernel, gtEvalQuotSurjective, gtShortExact,
      gtEvalQuotEqZeroIff, gtRemainder, gtIncludeKernelRemainder,
      gtRemainderEq, gtRemainderEqZeroIff, gtCoverageIff,
      gtMulVecIff, gtExistsMulVecIff, gtAllOnesCounterexample,
      gtEvaluate, gtKerEvaluate, gtObstructionSequence,
      gtFixedIffAnti, gtAtIffCollapse, gtTransport,
      gtChosen, gtReconstruct, gtProjector,
      gtProjectorSmul, gtProjectorNeg, gtProjectorIdempotent,
      gtReflectionSq, gtProjectorAction, gtSquare,
      gtComplementDescends, gtLiftOfNilpotentDefect, gtLiftOfNilpotentKer,
      gtSplitting, gtInclSignProj, gtTransferSign,
      gtTransferNeg, gtTransferInverse, gtNegOfMem,
      gtMinusEquiv, gtMinusEquivApply, gtMinusEquivSymmApply,
      gtTransferReconstruct, gtQ, gtA,
      gtC, gtPath, gtPathOne,
      gtPathFixed, gtNormQLe, gtScalarIdentity,
      gtQPath, gtQSmul, gtASmul,
      gtPathSmul, gtNormPathLe, gtContinuousPath,
      mnGradedOpenRestrictionSurjective, mnRationalChowOpenRestriction, mnRationalChowOpenRestrictionSurjective,
      mnExistsPrincipalRelationOpenLift, mnPrincipalRelationsMapOpenRestriction, mnRationalPrincipalRelationsMapOpenRestriction,
      mnGradedOpenRestrictionInjective, mnRationalChowOpenRestrictionBijective, mnRationalChowOpenEquiv,
      mnBoundaryLt, mnDegreeLe, mnGenericMem,
      mnBoundaryCycles, mnBoundaryChow, mnNoetherianOfFinite,
      mnSelfProductBoundaryChow, mnRestrictionBijective, mnRestrictionBijectiveOfDense,
      mnProductRestrictionBijective, mnFactor, mnFactorProjector,
      mnFactorNormAssoc, mnFactorProjectorIdem, mnFactorSource,
      mnFactorTarget, mnFactorSummandIso, mnFactorMap,
      mnFactorMapProjector, mnOfLifts, mnExtend,
      mnCompare, mnSign, mnSignIdem,
      mnSingle, mnSigned, mnSignedPairing,
      mnOfRulings, mnSurface, mnSurfaceProjector,
      mnComposition, mnCompositionObject, mnCompositionCompatible,
      mnCompositionRestrict, mnSide, mnPairOver,
      mnProjection, mnDegree, mnGrading,
      mnInclusion, mnGlobal, mnOverOpen,
      mnRestrict, mnCoverBijective, mnRestrictSurjective,
      mnExtendFactor, mnSurfaceExtension,
      mnSignExt, mnSurfaceEqSign,
      tpMemRangeIff, tpLiesOver, tpCover,
      tpEmbedding, tpFst, tpSnd,
      tpMemIff, tpTopPointsFinite, tpTopSupportsFinite,
      tpTopRelationsEqBot, tpTopClassEquiv, tpTopCoordinates,
      tpTopCoordinatesClass, tpTopAtPoint, tpTopAtPointClass,
      tpTopExt, tpTopReduced, tpTopAtPointReduced,
      tpSheets, tpSheetsPair, tpSheetsSquareMap,
      tpSheetsPairOver, tpSheetsExhaustive, tpSheetsMemGraph,
      tpRulingCover, tpGrading, tpChow,
      tpTop, tpDegree, tpEntry,
      tpExt, tpGraph, tpDiagonal,
      tpExchangeGraph, tpEntryGraph, tpEntryDiagonal,
      tpEntryExchange, tpAssemble, tpEntryAssemble,
      tpSample, tpSamplePair, tpAlong,
      tpAlongOver, tpChangeFirst, tpChangeFirstOver,
      tpConvolution, tpEntryConvolution, tpEntryExchangeLeft,
      tpDiagonalLeft, tpDiagonalRight, tpAssociative,
      tpProduct, tpExchangeSquare, tpNegative,
      tpPositive, tpComplementary, tpConvolutionEq,
      tpCompatible, tpRepresents, tpRepresentsCompatible,
      tpDescentIff, tpCompatibleOfExchange, tpDescend,
      tpEntryDescend, tpChangeFirstSquare, tpFirstIso,
      tpPushFirst, tpExchangePush, tpExchangeAction,
      tpExchangeOfPushforward, tpExchangeLaws, tpSurfaceOfGeneric,
      rmEqCoordinateEquations, rmEqCoordinateLabels,
      rmEqCover, rmEqLine, rmEqSurface,
      rmEqX, rmEqY, rmEqSpecialize,
      rmEqSpecializeSurjective, rmEqKerSpecialize, rmEqLeft,
      rmEqRight, rmEqZeroSection, rmEqLeftSurjective,
      rmEqRightSurjective, rmEqZeroSectionSurjective, rmEqBothLegs,
      rmEqLeftY, rmEqRightY, rmEqKerLeft,
      rmEqKerRight, rmEqKerZeroSection, rmEqXRegular,
      rmEqLeftYRegular, rmEqYRegular, rmEqRightResolution,
      rmEqRestrictMultiplication, rmEqRestrictedResolution, rmEqKoszul₂,
      rmEqKoszul₁, rmEqKoszulInjective, rmEqKoszulExact,
      rmEqKerIntersection, rmEqKoszulAugmentation, rmEqKoszulResolution,
      rmPushReduced, rmPushReducedEq, rmMemGenericPoints,
      rmStalkLength, rmFundamental, rmFundamentalEq,
      rmPushReducedVal, rmClosedClass, rmClosedClassTop,
      rmPushReducedExchange, rmBase, rmCover,
      rmLine, rmSurface, rmProjection,
      rmFinite, rmSwap, rmSwapOver,
      rmSwapSquare, rmLabel, rmMovedLabel,
      rmFirst, rmSecond, rmOrigin,
      rmFirstClosed, rmSecondClosed, rmOriginLabel,
      rmOriginMoved, rmRingSquare, rmSquare,
      rmIntersection, rmToBase, rmFirstOver,
      rmSecondOver, rmOuter, rmOuterGraph,
      rmOuterEq, rmOuterClosed, rmOuterRange,
      rmLastUnit, rmChart, rmChartIdentify,
      rmChartIdentifyLeft, rmChartIdentifyRight, rmChartIdentifySource,
      rmChartIdentifyTarget, rmChartSourceIso, rmChartLabelEq,
      rmFirstIso, rmSecondEq, rmCharts,
      rmGraphFactor, rmClosed, rmGraphRange,
      rmImageClass, rmImageClassEq, rmImageExchange,
      rmReducedOfCover, rmImageRepresentative, rmAffineImage,
      rmMiddleLeft, rmMiddleRight, rmMeeting,
      rmEndpoints, rmMovedProduct, rmMovedProductEq,
      rmOutgoing, rmReturning, rmSurfaceOfMoved,
      dvLengthQuotientPrincipalMul, dvLocalOrderIdealRatio, dvPrimeGerm,
      dvPrimeGermSelf, dvPrimeGermEqTop, dvPrimeGermEq,
      dvPrimeGermLength, dvPrimeClass, dvAmbientDivisorRelation,
      dvPrimeClassEqOfDivisor, dvFundamentalIntegral, dvClosedClassEqPrimeClass,
      dvA, dvB, dvAbEqXy,
      dvANeZero, dvYNeZero, dvAtRoot,
      dvAtRootApply, dvAtRootSurjective, dvKerAtRoot,
      dvRestrictLeft, dvRestrictRight, dvRestrictLeftSurjective,
      dvRestrictRightSurjective, dvRestrictLeftY, dvRestrictRightX,
      dvKerRestrictLeft, dvKerRestrictRight, dvYNotMemLeftLine,
      dvXNotMemRightLine, dvIsPrimeLeftLine, dvIsPrimeRightLine,
      dvIdealIdentity, dvChart, dvChartOfLines,
      dvChartAgree, dvChartBalanced, dvChartMemGeneric,
      dvChartGermNeZero, dvChartRatio, dvChartRatioGerm,
      dvChartRatioEq, dvOrder, dvCovers,
      dvDivisor, dvChow, dvClosedClassEq,
      dvTransposed, dvTransposedBound, dvReturningEqTranspose,
      residualDetect, residualGrow, residualLift, selectedLift, correctLift,
      otherSquare, projectedImage, fullImage, part, obstruction, obsLift, obs,
      splitCoverage, signedProjector, signIdem, signRange, testSplit,
      buildSquare, chosenSquare, squareCoverage, squareKernel, squareZero, squareSpan, witnessed,
      `HodgeConjecture.RealizationSquare, `HodgeConjecture.Specialization.aVanishingCycle,
      `HodgeConjecture.GeometricHodge.hodgeClasses, `HodgeConjecture.GeometricHodge.At,
      `HodgeConjecture.GeometricHodge.Statement, `HodgeConjecture.GeometricHodge.LocalData.cycleMap,
      `HodgeConjecture.GeometricHodge.LocalData.SupportSquare, `HodgeConjecture.GeometricHodge.ker_period,
      `HodgeConjecture.GeometricHodge.PeriodTest, `HodgeConjecture.GeometricHodge.ChartData] do
    unless (solution.find? decl).isSome do throwError "Missing {decl}"
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"PASS {decl} with {axioms.toList}"

/- A commuting square with nonzero obstruction. For the empty target
   the same diagram has zero obstruction, despite failing full coverage. -/
section

open HodgeConjecture LinearMap

private def blind : RealizationSquare (0 : ℚ →ₗ[ℚ] ℚ) :=
  ⟨1, 1, by exact one_mul _, by exact one_mul _, fun _ ↦ rfl⟩

example : ¬ Subsingleton (blind.Obstruction ⊤) := by
  intro h
  have h1 : (1 : ℚ) ∈ range (0 : ℚ →ₗ[ℚ] ℚ) :=
    (blind.obstruction_iff ⊤).mp h ⟨⟨1,rfl⟩,trivial⟩
  simp at h1

example : Subsingleton (blind.Obstruction ⊥) := by
  rw [blind.obstruction_iff]
  exact le_trans inf_le_right bot_le

end

/- A test can see both (1,1) and the first axis while the second
   coordinate still obstructs recovery. Together the two axes suffice. -/
section

open HodgeConjecture LinearMap

private abbrev axis₁ : Submodule ℚ (ℚ × ℚ) := ker (snd ℚ ℚ ℚ)
private abbrev axis₂ : Submodule ℚ (ℚ × ℚ) := ker (fst ℚ ℚ ℚ)

example : (∃ φ : Module.Dual ℚ (ℚ × ℚ), φ (1, 1) ≠ 0 ∧ ∃ v ∈ axis₁, φ v ≠ 0) ∧
    (1, 1) ∉ (⊥ : Submodule ℚ (ℚ × ℚ)) ⊔ ⨆ _ : Unit, axis₁ := by
  refine ⟨⟨fst ℚ ℚ ℚ, one_ne_zero, (1, 0), rfl, one_ne_zero⟩, ?_⟩
  intro h
  obtain ⟨_, v, hv, hne⟩ := (Residual.mem_iff_detected ⊥ (fun _ : Unit ↦ axis₁) (1, 1)).mp
    h (snd ℚ ℚ ℚ) (by simp) one_ne_zero
  exact hne (mem_ker.mp hv)

example : (1, 1) ∈ (⊥ : Submodule ℚ (ℚ × ℚ)) ⊔
    ⨆ b : Bool, (if b then axis₁ else axis₂) := by
  apply (Residual.mem_iff_detected _ _ _).mpr
  intro φ _ h
  by_cases h₁ : φ (1, 0) = 0
  · refine ⟨false, (0, 1), rfl, ?_⟩
    intro h₂
    apply h
    rw [show ((1, 1) : ℚ × ℚ) = (1, 0) + (0, 1) by simp, map_add, h₁, h₂, zero_add]
  · exact ⟨true, (1, 0), rfl, h₁⟩

end
