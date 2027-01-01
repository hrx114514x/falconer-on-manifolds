import Falconer.RenGraphRankMPair

namespace Falconer
noncomputable section
open Classical Finset Set Filter
open scoped BigOperators Topology
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The stronger actual plate profile by itself gives a dual degree
ratio bound at every s ≤ min(t,κ), including q=0. This uses the
original common-edge count and the exact dyadic energy at s. -/
theorem renGraph_rankM_ratio (b : OrthonormalBasis (Fin d) ℝ E) (N m : ℕ)
    (B C s Kp Kt : ℝ) (hB : 0≤B) (hC : 0≤C) (hs : 0≤s) (hKp : 1≤Kp) (hKt : 1≤Kt)
    (hm : 1 ≤ m) (hmd : m ≤ d)
    (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
    (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ)
    (hgeom : renGraphNiceGeometry b (renDepthRadius N) B C o P T F D)
    (hpoint : renGraphPointProfile b (renDepthRadius N) o P Kp s)
    (hplate : renGraphPlateProfile b (renDepthRadius N) C P F D m Kt s) :
    let δ := renDepthRadius N
    (D:ℝ)*δ^(-s)≤(1+(N+1:ℕ)*2^s)*(Kp*4^s)*Kt*(renGraphPairPlateCost d B C)^s*T.card := by
  dsimp only
  let δ := renDepthRadius N
  let A := renGraphPairPlateCost d B C
  let U := (1+(N+1:ℕ)*2^s)*(Kp*4^s)
  let V := Kt*A^s*D*δ^s
  have hδ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hD : 0<(D:ℝ) := by exact_mod_cast hgeom.2.1
  have hP : 0<(P.card:ℝ) := by exact_mod_cast hgeom.1.card_pos
  have hV : 0≤V := by unfold V A renGraphPairPlateCost; positivity
  have hsum (p : Fin d→ℤ) (hp : p∈P) :
      ∑ p'∈P,((F p∩F p').card:ℝ)≤V*(U*P.card) := by
    have henergy := ren_dual_dyadic_energy P p (renGraphPairDistance o δ) N s (Kp*4^s) hs
      (one_le_mul_of_one_le_of_one_le hKp (Real.one_le_rpow (by norm_num) hs))
      (renGraph_pair_ball_count b hδ o P Kp s hKp hs hpoint p)
      (fun z _=>by unfold renGraphPairDistance; positivity)
    calc
      _ ≤ ∑ p'∈P,V*(max δ (renGraphPairDistance o δ p p'))^(-s) :=
        Finset.sum_le_sum (fun p' hp'=>renGraph_common_pair_rankM b hδ hδ1 hB hC m hm hmd
          o P T F D hgeom s Kt hs hKt hplate p p' hp hp')
      _ = _ := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left henergy hV
  have hCS := ren_dual_incidence_energy P T F D (fun p hp=>⟨(hgeom.2.2.2.2 p hp).1,(hgeom.2.2.2.2 p hp).2.1⟩)
  have hmain : (D:ℝ)^2≤U*V*T.card := by
    have hsum' : ∑ p∈P,∑ p'∈P,((F p∩F p').card:ℝ)≤V*(U*P.card)*P.card := by
      calc
        _ ≤ ∑ _p∈P,V*(U*P.card) := Finset.sum_le_sum hsum
        _ = _ := by simp; ring
    have hh := hCS.trans (mul_le_mul_of_nonneg_left hsum' (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_right _ (pow_pos hP 2)
    calc
      _ = ((P.card:ℝ)*D)^2 := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hcoeff : 0<(D:ℝ)*δ^s := mul_pos hD (Real.rpow_pos_of_pos hδ _)
  apply (le_of_mul_le_mul_right _ hcoeff)
  calc
    _ = (D:ℝ)^2 := by
      rw [show (D:ℝ)*δ^(-s)*(D*δ^s)=D^2*(δ^(-s)*δ^s) by ring,
        ←Real.rpow_add hδ,neg_add_cancel,Real.rpow_zero,mul_one]
    _ ≤ _ := hmain.trans_eq (by unfold U V A; ring)

/-- Strict dual gain in the boundary range q<min(t,κ), using only the
actual original graph. The small common exponent absorbs the finite
geometric constants and the dyadic logarithm. -/
theorem renGraph_rankM_easy_gain (b : OrthonormalBasis (Fin d) ℝ E) (m : ℕ)
    (B C q t κ : ℝ) (hB : 0≤B) (hC : 0≤C) (hq : 0≤q)
    (hqt : q<t) (hqκ : q<κ) (hm : 1 ≤ m) (hmd : m ≤ d) :
    ∃ ε > 0,∃ N₀ : ℕ,∀ N≥N₀,
      ∀ (o : Fin d→ℝ) (P : Finset (Fin d→ℤ)) (T : Finset (RenGraphNetTube d))
      (F : (Fin d→ℤ)→Finset (RenGraphNetTube d)) (D : ℕ),
      let δ := renDepthRadius N
      renGraphNiceGeometry b δ B C o P T F D →
      renGraphPointProfile b δ o P (δ^(-ε)) t →
      renGraphPlateProfile b δ C P F D m (δ^(-ε)) κ →
      (D:ℝ)*δ^(-q-ε)≤T.card := by
  let s := (q+min t κ)/2
  have hqs : q<s := by unfold s; have := lt_min hqt hqκ; linarith
  have hst : s≤t := by unfold s; have := min_le_left t κ; linarith
  have hsκ : s≤κ := by unfold s; have := min_le_right t κ; linarith
  have hs : 0≤s := hq.trans hqs.le
  let v := (s-q)/2
  have hv : 0<v := by unfold v; linarith
  have hCost := ren_subpower_graph_weak_cost (ι:=Unit) d 1 (fun _=>B) B C s s 1 hC
    (fun _=>⟨hB,le_rfl⟩) (hKp:=ren_subpower_input ()) (hKt:=ren_subpower_input ())
  obtain ⟨e,he,N₀,hCost⟩ := hCost v hv
  let ε := min e v
  have hε : 0<ε := lt_min he hv
  refine ⟨ε,hε,N₀,?_⟩
  intro N hN o P T F D
  dsimp only
  let δ := renDepthRadius N
  let K := δ^(-ε)
  intro hgeom hpoint hplate
  have hδ := renDepthRadius_pos N
  have hδ1 : δ≤1 := by unfold δ renDepthRadius; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hK : 1≤K := by unfold K; simpa using (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -ε≤0 by linarith))
  have hK' : K≤δ^(-e) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg (min_le_left _ _))
  have hp : renGraphPointProfile b δ o P K s := by
    intro c R hR hR1
    exact (hpoint c R hR hR1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hR) hR1 hst) (by positivity))
  have ht' : renGraphPlateProfile b δ C P F D m K s := by
    intro p hp c W hW R hR hR1
    exact (hplate p hp c W hW R hR hR1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hR) hR1 hsκ) (by positivity))
  have hh := renGraph_rankM_ratio b N m B C s K K hB hC hs hK hK hm hmd o P T F D hgeom hp ht'
  have hc := (hCost N hN (fun _=>K) (fun _=>⟨hK,hK'⟩)).2
  change renGraphDualWeakCost d (1*N) B C K K s s 1≤δ^(-v) at hc
  simp [renGraphDualWeakCost] at hc
  have hh' : (D:ℝ)*δ^(-s)≤δ^(-v)*T.card := hh.trans (mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_add,Nat.cast_one,mul_assoc] using hc) (Nat.cast_nonneg _))
  apply (le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hδ (-v)))
  calc
    _ = (D:ℝ)*δ^(-q-ε-v) := by rw [show δ^(-v)*(D*δ^(-q-ε))=(D:ℝ)*(δ^(-q-ε)*δ^(-v)) by ring,←Real.rpow_add hδ]; congr 1 <;> ring
    _ ≤ (D:ℝ)*δ^(-s) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (by have := min_le_right e v; unfold ε v at *; linarith)) (Nat.cast_nonneg _)
    _ ≤ _ := hh'

end
end Falconer
