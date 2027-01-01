import Falconer.RenGraphRegularRelativeUniform
import Falconer.RenGraphRegularRelativeFixedWidth

namespace Falconer
noncomputable section
open Classical Finset Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
/-- Uniform actual half-scale regular gain across every admissible
slope in a fixed compact interval. -/
theorem renGraphRegularRelative_fixed_width_uniform
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (q κ L U : ℝ) (hLU : L ≤ U)
    (H : ∀ t∈Icc L U,∃ e>0,∀ B C : ℝ,0≤B → 0≤C → ∃ N,renGraphRegularRelative b k B C q t κ e N) :
    ∃ e>0,∀ B C : ℝ,0≤B → 0≤C → ∃ N,∀ t∈Icc L U,renGraphRegularRelative b k B C q t κ e N := by
  let A := Icc L U
  have HH (t : A) := H t t.property
  choose e he hP using HH
  let V (t : A) := Ioo ((t:ℝ)-e t/8) ((t:ℝ)+e t/8)
  have hVo : ∀ t,IsOpen (V t) := fun _=>isOpen_Ioo
  have hV : A ⊆ ⋃t,V t := by
    intro t ht
    apply mem_iUnion.mpr
    refine ⟨⟨t,ht⟩,?_⟩
    change t-e ⟨t,ht⟩/8<t ∧ t<t+e ⟨t,ht⟩/8
    constructor <;> linarith [he ⟨t,ht⟩]
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover V hVo hV
  have hFn : F.Nonempty := by
    have hmem := hF (show L∈A from ⟨le_rfl,hLU⟩)
    obtain ⟨t,ht⟩ := mem_iUnion.mp hmem
    obtain ⟨htF,_⟩ := mem_iUnion.mp ht
    exact ⟨t,htF⟩
  obtain ⟨t₀,ht₀,hMin⟩ := Finset.exists_min_image F e hFn
  let ε := e t₀/4
  have hε : 0<ε := div_pos (he t₀) (by norm_num)
  refine ⟨ε,hε,?_⟩
  intro B C hB hC
  have HP (u : A) := hP u B C hB hC
  choose N hN using HP
  let N₀ := F.sup N
  refine ⟨N₀,?_⟩
  intro t ht
  obtain ⟨u,hu⟩ := mem_iUnion.mp (hF ht)
  obtain ⟨huF,huV⟩ := mem_iUnion.mp hu
  have hE : ε ≤ e u/4 := by unfold ε; linarith [hMin u huF]
  have hdist : |t-(u:ℝ)|<e u/8 := by
    change (u:ℝ)-e u/8<t ∧ t<(u:ℝ)+e u/8 at huV
    exact abs_lt.mpr ⟨by linarith [huV.1],by linarith [huV.2]⟩
  have HN : N u ≤ N₀ := Finset.le_sup huF
  have h := renGraphRegularRelative_near b k B C q u t κ (e u) ε (N u) (he u) hε hE hdist (hN u)
  intro n hn
  exact h n (HN.trans hn)


/-- Actual compact high-slope regular gain, with a fixed choice of gain
exponent made before both original geometry widths. -/
theorem renGraph_regular_relative_fixed_width_uniform
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (hk : k+2 ≤ d)
    (q κ β L U : ℝ) (hq : 0<q)
    (hqk : q<(k:ℝ)+1) (hL : q<L) (hLU : L ≤ U) (hU : U ≤ (d-1:ℕ))
    (hβ : 0<β) (hβL : β ≤ L-(k:ℝ)) (hβκ : β ≤ κ)
    (hβ1 : renRegularFixedKappa k β ≤ 1) :
    ∃ e>0,∀ B C : ℝ,0≤B → 0≤C → ∃ N,∀ t∈Icc L U,renGraphRegularRelative b k B C q t κ e N := by
  apply renGraphRegularRelative_fixed_width_uniform b k q κ L U hLU
  intro t ht
  have hqt : q<t := hL.trans_le ht.1
  have hβt : β ≤ t-(k:ℝ) := hβL.trans (sub_le_sub_right ht.1 _)
  exact renGraph_regular_dual_relative_fixed_width b k hk q t κ β hq hqt hqk
    (ht.2.trans hU) hβ hβt hβκ hβ1

end
end Falconer
