import Falconer.RenGraphRegularDualRelativeFromHe

namespace Falconer
noncomputable section
open Classical Finset Set Metric
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact finite relative regular lower bound at a slope and loss. -/
def renGraphRegularRelative (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ)
    (B C q t κ e : ℝ) (N : ℕ) : Prop :=
  ∀ n≥N, ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
      (Kp Kr Kt KtM : ℝ),
      let δ := renDepthRadius n
      1 ≤ Kp → 1 ≤ Kr → 1 ≤ Kt → 1 ≤ KtM →
      Kp ≤ δ^(-e) → Kr ≤ δ^(-e) → Kt ≤ δ^(-e) → KtM ≤ δ^(-e) →
      renGraphNiceGeometry b (renDepthRadius (2*n)) B C o P T F D →
      renGraphPointProfile b (renDepthRadius (2*n)) o P Kp t →
      ((P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) δ)).card:ℝ) ≤ Kr*δ^(-t) →
      renGraphPlateProfile b (renDepthRadius (2*n)) C P F D 1 Kt q →
      renGraphPlateProfile b (renDepthRadius (2*n)) C P F D (k+1) KtM κ →
      (D:ℝ)*δ^(-2*q-e)<(T.card:ℝ)

/-- The regular relative incidence inequality is stable for nearby
point slopes, with losses measured relative to the same half scale.
No change of actual graph, cells, or local tube family is required. -/
theorem renGraphRegularRelative_near
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ)
    (B C q t s κ e a : ℝ) (N : ℕ)
    (he : 0<e) (ha : 0<a) (hae : a ≤ e/4) (hst : |s-t|<e/8)
    (H : renGraphRegularRelative b k B C q t κ e N) :
    renGraphRegularRelative b k B C q s κ a N := by
  intro n hn o P T F D Kp Kr Kt KtM
  let δ := renDepthRadius n
  dsimp only
  intro hKp hKr hKt hKM hKp' hKr' hKt' hKM' hg hp hr ht hM
  have hδ : 0<δ := renDepthRadius_pos n
  have hδ1 : δ ≤ 1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hδ2 : renDepthRadius (2*n)=δ^2 := by unfold δ renDepthRadius; rw [Nat.mul_comm 2 n,pow_mul]
  have hh := abs_lt.mp hst
  let Kp' := Kp*δ^(-e/4)
  let Kr' := Kr*δ^(-e/8)
  have h1 : 1 ≤ δ^(-e/4) := by simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -e/4 ≤ 0 by linarith)
  have h2 : 1 ≤ δ^(-e/8) := by simpa using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -e/8 ≤ 0 by linarith)
  have hp' : renGraphPointProfile b (renDepthRadius (2*n)) o P Kp' t := by
    intro c r hδr hr1
    have hr0 : 0<r := (renDepthRadius_pos _).trans_le hδr
    have hpow : r^s ≤ r^t*δ^(-e/4) := by
      calc
        r^s ≤ r^(t-e/8) := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)
        _ = r^t*r^(-e/8) := by rw [show t-e/8=t+(-e/8) by ring,Real.rpow_add hr0]
        _  ≤  r^t*(renDepthRadius (2*n))^(-e/8) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (renDepthRadius_pos _) hδr (by linarith)) (Real.rpow_nonneg hr0.le _)
        _ = _ := by rw [hδ2,←Real.rpow_natCast_mul hδ.le]; congr 2; ring
    exact (hp c r hδr hr1).trans ((mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ Kp*P.card)).trans_eq (by unfold Kp'; ring))
  have hr' : ((P.image (RenGraphNetTube.coarsePoint o (renDepthRadius (2*n)) δ)).card:ℝ) ≤ Kr'*δ^(-t) := by
    apply hr.trans
    unfold Kr'
    calc
      Kr*δ^(-s) ≤ Kr*δ^(-t-e/8) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (by linarith)
      _ = _ := by rw [show -t-e/8=(-e/8)+(-t) by ring,Real.rpow_add hδ]; ring
  have hKp'' : Kp' ≤ δ^(-e) := by
    calc
      _  ≤  δ^(-a)*δ^(-e/4) := mul_le_mul_of_nonneg_right hKp' (Real.rpow_nonneg hδ.le _)
      _ = δ^(-a+(-e/4)) := (Real.rpow_add hδ _ _).symm
      _  ≤  _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hKr'' : Kr' ≤ δ^(-e) := by
    calc
      _  ≤  δ^(-a)*δ^(-e/8) := mul_le_mul_of_nonneg_right hKr' (Real.rpow_nonneg hδ.le _)
      _ = δ^(-a+(-e/8)) := (Real.rpow_add hδ _ _).symm
      _  ≤  _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hcost : δ^(-a) ≤ δ^(-e) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hgain := H n hn o P T F D Kp' Kr' Kt KtM
    (one_le_mul_of_one_le_of_one_le hKp h1) (one_le_mul_of_one_le_of_one_le hKr h2) hKt hKM
    hKp'' hKr'' (hKt'.trans hcost) (hKM'.trans hcost) hg hp' hr' ht hM
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (Nat.cast_nonneg D)).trans_lt hgain

/-- Uniform actual half-scale regular gain across every admissible
slope in a fixed compact interval. -/
theorem renGraphRegularRelative_uniform
    (b : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (B C q κ L U : ℝ) (hLU : L ≤ U)
    (H : ∀ t∈Icc L U,∃ e>0,∃ N,renGraphRegularRelative b k B C q t κ e N) :
    ∃ e>0,∃ N,∀ t∈Icc L U,renGraphRegularRelative b k B C q t κ e N := by
  let A := Icc L U
  have HH (t : A) := H t t.property
  choose e he N hP using HH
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
  let N₀ := F.sup N
  have hε : 0<ε := div_pos (he t₀) (by norm_num)
  refine ⟨ε,hε,N₀,?_⟩
  intro t ht
  obtain ⟨u,hu⟩ := mem_iUnion.mp (hF ht)
  obtain ⟨huF,huV⟩ := mem_iUnion.mp hu
  have hE : ε ≤ e u/4 := by unfold ε; linarith [hMin u huF]
  have hdist : |t-(u:ℝ)|<e u/8 := by
    change (u:ℝ)-e u/8<t ∧ t<(u:ℝ)+e u/8 at huV
    exact abs_lt.mpr ⟨by linarith [huV.1],by linarith [huV.2]⟩
  have HN : N u ≤ N₀ := Finset.le_sup huF
  have h := renGraphRegularRelative_near b k B C q u t κ (e u) ε (N u) (he u) hε hE hdist (hP u)
  intro n hn
  exact h n (HN.trans hn)

end
end Falconer
