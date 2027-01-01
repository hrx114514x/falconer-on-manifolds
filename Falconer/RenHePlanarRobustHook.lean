import Falconer.RenScalarPlanarGeometry
import Mathlib.Topology.Compactness.Compact

namespace Falconer
noncomputable section
open Set Finset Metric
open scoped BigOperators
open Classical
set_option maxHeartbeats 500000
local notation "E" => EuclideanSpace ℝ (Fin 2)
universe u

/-- Explicit independent finite-coordinate rank-one specialization of
He, *Orthogonal projections of discretized sets*, Theorem 1
(arXiv:1710.00795, p.2), where the rank-one theorem is Bourgain's.
Schubert caps are exact determinants. Orthogonal projection onto a
unit line is identified isometrically with its scalar inner product.
This is a hypothesis, not a claimed formal proof of the deep theorem. -/
def renHePlanarRobust (α κ : ℝ) : Prop :=
  ∃ ε : ℝ, 0<ε ∧ ∃ δ₀ : ℝ,0<δ₀ ∧ ∀ δ : ℝ,0 < δ  →  δ ≤ δ₀  →  δ < 1  →
    ∀ (K : Finset E) (ω : Type u) [Fintype ω] (v : ω → E) (u : ω → ℝ),
    (∀ p∈K,‖p‖ ≤ 1)  →  (∀j,‖v j‖=1)  →  (∀j,0 ≤ u j)  →  (∑j,u j=1)  →
    δ^(-α+ε) ≤ (renBSGBallNum δ (K:Set E):ℝ)  →
    (∀ r≥δ,∀c:E,
      (renBSGBallNum δ (↑(K.filter (fun p=>dist p c ≤ r)):Set E):ℝ) ≤
        δ^(-ε)*r^κ*renBSGBallNum δ (K:Set E))  →
    (∀ r≥δ,∀ w:E,‖w‖=1  →
      (∑j,if |renPlanarDet (v j) w| ≤ r then u j else 0) ≤ δ^(-ε)*r^κ)  →
    ∃ j : ω, ∀ G⊆K,
      δ^ε*(renBSGBallNum δ (K:Set E):ℝ) ≤ renBSGBallNum δ (G:Set E)  →
      δ^(-α/2-ε) ≤ (renBSGBallNum δ (G.image (renPlanarProjection (v j)):Set ℝ):ℝ)

/-- The robust rank-one projection theorem can be made uniform in
the actual planar entropy exponent on any fixed compact interval
strictly inside (0,2). A finite subcover of the individual exponent
windows avoids any unproved continuity of the theorem's ε(α,κ). -/
theorem renHePlanarRobust_uniform {αmin αmax κ : ℝ}
    (hlo : 0 < αmin) (hhi : αmax < 2) (hLH : αmin ≤ αmax)
    (H : ∀ α∈Icc αmin αmax,renHePlanarRobust.{u} α κ) :
    ∃ ε : ℝ, 0<ε ∧ ∃ δ₀ : ℝ,0<δ₀ ∧ ∀ δ : ℝ,0 < δ  →  δ ≤ δ₀  →  δ < 1  →
      ∀ (K : Finset E) (ω : Type u) [Fintype ω] (v : ω → E) (u : ω → ℝ),
      (∀ p∈K,‖p‖ ≤ 1)  →  (∀j,‖v j‖=1)  →  (∀j,0 ≤ u j)  →  (∑j,u j=1)  →
      δ^(-αmin) ≤ (renBSGBallNum δ (K:Set E):ℝ)  →
      (renBSGBallNum δ (K:Set E):ℝ) ≤ δ^(-αmax)  →
      (∀ r≥δ,∀c:E,
        (renBSGBallNum δ (↑(K.filter (fun p=>dist p c ≤ r)):Set E):ℝ) ≤
          δ^(-ε)*r^κ*renBSGBallNum δ (K:Set E))  →
      (∀ r≥δ,∀ w:E,‖w‖=1  →
        (∑j,if |renPlanarDet (v j) w| ≤ r then u j else 0) ≤ δ^(-ε)*r^κ)  →
      ∃ j : ω, ∀ G⊆K,
        δ^ε*(renBSGBallNum δ (K:Set E):ℝ) ≤ renBSGBallNum δ (G:Set E)  →
        δ^(-ε)*Real.sqrt (renBSGBallNum δ (K:Set E):ℝ) ≤
          (renBSGBallNum δ (G.image (renPlanarProjection (v j)):Set ℝ):ℝ) := by
  let A := Icc αmin αmax
  have H' (a : ↥A) := H a a.property
  choose e he d hd hP using H'
  let U (a : ↥A) := Ioo ((a:ℝ)-e a/2) ((a:ℝ)+e a/2)
  have hUo : ∀a,IsOpen (U a) := fun _=>isOpen_Ioo
  have hU : A ⊆ ⋃ a,U a := by
    intro a ha
    apply mem_iUnion.mpr
    refine ⟨⟨a,ha⟩,?_⟩
    change a-e ⟨a,ha⟩/2 < a ∧ a < a+e ⟨a,ha⟩/2
    constructor  <;> linarith [he ⟨a,ha⟩]
  obtain ⟨T,hT⟩ := isCompact_Icc.elim_finite_subcover U hUo hU
  have hTn : T.Nonempty := by
    have Ht : αmin∈⋃a∈T,U a := hT ⟨le_rfl,hLH⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp Ht
    obtain ⟨haT,_⟩ := mem_iUnion.mp ha
    exact ⟨a,haT⟩
  obtain ⟨a₀,ha₀,hmin⟩ := Finset.exists_min_image T e hTn
  obtain ⟨a₁,ha₁,hdmin⟩ := Finset.exists_min_image T d hTn
  let ε:=e a₀/4
  have hε : 0 < ε := div_pos (he a₀) (by norm_num)
  refine ⟨ε,hε,d a₁,hd a₁,?_⟩
  intro δ hδ hdδ hδ1 K ω _ v u hK hv hu hut hNlo hNhi hKcap hUcap
  let N : ℝ:=renBSGBallNum δ (K:Set E)
  have hN : 0 < N := (Real.rpow_pos_of_pos hδ _).trans_le hNlo
  let t := -(Real.log N)/(Real.log δ)
  have hlog := Real.log_neg hδ hδ1
  have hNt : N=δ^(-t) := by
    rw [Real.rpow_def_of_pos hδ]
    have heq : Real.log δ*(-t)=Real.log N := by
      rw [show -t=Real.log N/Real.log δ by unfold t; ring,mul_comm,div_mul_cancel₀ _ hlog.ne]
    rw [heq,Real.exp_log hN]
  have ht : t∈A := by
    change αmin≤t ∧ t≤αmax
    constructor
    · apply le_of_not_gt
      intro Ht
      have Hlt := Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 (show -αmin < -t by linarith)
      -- monotonicity reverses the exponent on δ < 1.
      rw [←hNt] at Hlt
      exact (not_lt_of_ge hNlo) Hlt
    · apply le_of_not_gt
      intro Ht
      have Hlt := Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 (show -t < -αmax by linarith)
      rw [←hNt] at Hlt
      exact (not_lt_of_ge hNhi) Hlt
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hT ht)
  obtain ⟨haT,hat⟩ := mem_iUnion.mp ha
  change (a:ℝ)-e a/2 < t ∧ t < (a:ℝ)+e a/2 at hat
  have hεa : ε ≤ e a/4 := div_le_div_of_nonneg_right (hmin a haT) (by norm_num)
  have hεa' : ε ≤ e a := by linarith [he a]
  have hδa : δ ≤ d a := hdδ.trans (hdmin a haT)
  have hN' : δ^(-(a:ℝ)+e a) ≤ N := by
    rw [hNt]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith [hat.1,he a])
  have hKcap' (r : ℝ) (hr : δ ≤ r) (c : E) :
      (renBSGBallNum δ (↑(K.filter (fun p=>dist p c ≤ r)):Set E):ℝ) ≤
        δ^(-e a)*r^κ*renBSGBallNum δ (K:Set E) := by
    apply (hKcap r hr c).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith))
        (Real.rpow_nonneg (hδ.le.trans hr) _)) (Nat.cast_nonneg _)
  have hUcap' (r : ℝ) (hr : δ ≤ r) (w : E) (hw : ‖w‖=1) :
      (∑j,if |renPlanarDet (v j) w| ≤ r then u j else 0) ≤ δ^(-e a)*r^κ :=
    (hUcap r hr w hw).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (Real.rpow_nonneg (hδ.le.trans hr) _))
  obtain ⟨j,hj⟩ := hP a δ hδ hδa hδ1 K ω v u hK hv hu hut hN' hKcap' hUcap'
  refine ⟨j,?_⟩
  intro G hG hGsize
  have hGsize' : δ^(e a)*N ≤ renBSGBallNum δ (G:Set E) :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hεa') hN.le).trans hGsize
  apply le_trans _ (hj G hG hGsize')
  change δ^(-ε)*Real.sqrt N ≤ _
  rw [hNt,Real.sqrt_eq_rpow,←Real.rpow_mul hδ.le,←Real.rpow_add hδ]
  exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith [hat.2,he a,hεa])

end
end Falconer
