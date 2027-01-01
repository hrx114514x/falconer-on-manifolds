import Falconer.RenProjectionPairTrim


namespace Falconer
noncomputable section
open Classical
variable {Y : Type*} [DecidableEq Y]

/-- Simultaneous finite Markov good set for two actual nonnegative
energies. This retains half of the original tube-axis labels and
costs factor four in each estimate independently. -/
theorem ren_two_energy_good_axes
    (G : Finset Y) (f g : Y → ℝ) (K L : ℝ)
    (hK : 0<K) (hL : 0<L)
    (hf : ∀ y∈G,0≤f y) (hg : ∀ y∈G,0≤g y)
    (hfm : ∑ y∈G,f y≤K*G.card) (hgm : ∑ y∈G,g y≤L*G.card) :
    ∃ S : Finset Y,S⊆G ∧ (G.card:ℝ)≤2*S.card ∧
      ∀ y∈S,f y≤4*K ∧ g y≤4*L := by
  let H := fun y => f y/K+g y/L
  have hH (y : Y) (hy : y∈G) : 0≤H y := add_nonneg (div_nonneg (hf y hy) hK.le) (div_nonneg (hg y hy) hL.le)
  have hfm' : (∑ y∈G,f y)/K≤G.card := (div_le_iff₀ hK).mpr (hfm.trans_eq (by ring))
  have hgm' : (∑ y∈G,g y)/L≤G.card := (div_le_iff₀ hL).mpr (hgm.trans_eq (by ring))
  have hHm : ∑ y∈G,H y≤2*G.card := by
    dsimp [H]
    rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.sum_div]
    linarith
  let S := G.filter fun y=>H y≤2*2
  have hS := ren_finite_markov_half G H 2 (by norm_num) hH hHm
  refine ⟨S,Finset.filter_subset _ _,hS,?_⟩
  intro y hy
  obtain ⟨hyG,hyH⟩ := Finset.mem_filter.mp hy
  have hh : f y/K+g y/L≤4 := by norm_num [H] at hyH ⊢; exact hyH
  constructor
  · apply (div_le_iff₀ hK).mp
    linarith [div_nonneg (hg y hyG) hL.le]
  · apply (div_le_iff₀ hL).mp
    linarith [div_nonneg (hf y hyG) hK.le]

end
end Falconer
