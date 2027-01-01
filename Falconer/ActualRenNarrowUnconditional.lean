import Falconer.RenGraphDualNiceGeneralUnconditionalFixedWidth
import Falconer.ActualRenNarrowFromUniform

namespace Falconer
noncomputable section

/-- Actual even/odd radial narrow incidence input, completely
discharged by the unconditional width-uniform original Ren graph
theorem. No geometric or analytic incidence supposition remains. -/
theorem actualRenNarrowInput_unconditional {d : ℕ}
    (hd : 2 ≤ d) (basis : OrthonormalBasis (Fin d) ℝ (RenGraphSampleSpace d)) :
    ActualRenNarrowInput basis := by
  exact actualRenNarrowInput_from_uniform hd basis
    (fun k hk q t κ hq hqk ht htd hκ=>
      renGraph_dual_nice_general_fixed_width_unconditional basis k hk q t κ hq hqk ht htd hκ)

end
end Falconer
