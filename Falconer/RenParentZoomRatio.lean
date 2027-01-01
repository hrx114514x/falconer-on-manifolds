import Falconer.RenParentMultiscaleProduct
import Falconer.RenGlobalParentIncidenceBin

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq U]

set_option maxHeartbeats 1000000 in
/-- A many-to-one zoom of fine tube labels preserves the relevant
global/local cardinal ratio up to explicit logarithmic factors.
The output also inherits every original test under actual pullback,
using a per-point weighted parent selection on the same fibers. -/
theorem ren_parent_zoom_ratio
    (P : Finset X) (T : Finset Y) (F : X → Finset Y)
    (π : Y → U) (D : ℕ) (hP : P.Nonempty) (hD : 0<D)
    (hF : ∀ p∈P, F p⊆T ∧ (F p).card=D) :
    let J : ℝ := (Nat.log 2 T.card+1:ℕ)
    ∃ (P' : Finset X) (T' : Finset U) (F' : X → Finset U) (D' : ℕ),
      P'.Nonempty ∧ 0<D' ∧ P'⊆P ∧ T'⊆T.image π ∧
      (P.card:ℝ)≤2*J^2*P'.card ∧
      (∀ p∈P', F' p⊆T' ∧ (F' p).card=D' ∧ F' p⊆(F p).image π) ∧
      (T'.card:ℝ)*D≤16*J^2*T.card*D' ∧
      (∀ p∈P', ∀ (V : U → Prop) [DecidablePred V]
        (H : Y → Prop) [DecidablePred H] (K : ℝ), 0≤K →
        (∀ t∈F p, V (π t) → H t) →
        (((F p).filter H).card:ℝ)≤K*D →
        (((F' p).filter V).card:ℝ)≤8*J^2*K*D') := by
  dsimp only
  let J : ℝ := (Nat.log 2 T.card+1:ℕ)
  have hJ : 1≤J := by dsimp only [J]; push_cast; linarith [show 0≤(Nat.log 2 T.card:ℝ) by positivity]
  have hD0 : 0<(D:ℝ) := by exact_mod_cast hD
  obtain ⟨P₀,G₀,B,L,hP₀,hPsub,hL,hPsize,hBsub,hBL,hcap,hG₀⟩ :=
    ren_global_parent_incidence_bin P T F π D hP hD hF
  let good := fun p (G : Finset Y) (L' : ℕ) =>
    G.Nonempty ∧ G⊆G₀ p ∧ 0<L' ∧
    (G₀ p).card≤(Nat.log 2 (G₀ p).card+1)*G.card ∧
    (∀ u∈G.image π, L'≤(renParentFibre G π u).card ∧
      (renParentFibre G π u).card<2*L')
  have hex (p : X) : ∃ G L', p∈P₀ → good p G L' := by
    by_cases hp : p∈P₀
    · have hnon : (G₀ p).Nonempty := Finset.card_pos.mp (by
        by_contra! h
        have hbad := (hG₀ p hp).2.1
        rw [Nat.le_zero.mp h,Nat.cast_zero,mul_zero] at hbad
        exact (not_le_of_gt hD0) hbad)
      obtain ⟨G,L',hG,hsub,hL',hsize,hbin⟩ := ren_weighted_parent_bin (G₀ p) π hnon
      exact ⟨G,L',fun _ => ⟨hG,hsub,hL',hsize,fun u hu => ⟨(hbin u hu).1,(hbin u hu).2.1⟩⟩⟩
    · exact ⟨∅,0,fun h => (hp h).elim⟩
  choose G L' hgood using hex
  let F₀ := fun p => (G p).image π
  have hF₀ (p : X) (hp : p∈P₀) : (F₀ p).Nonempty ∧ F₀ p⊆B := by
    refine ⟨(hgood p hp).1.image _,?_⟩
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    exact (hG₀ p hp).2.2 (Finset.mem_image_of_mem _ ((hgood p hp).2.1 ht))
  have hBcard : B.card≤T.card := (Finset.card_le_card hBsub).trans Finset.card_image_le
  have hGcard (p : X) (hp : p∈P₀) : (G₀ p).card≤T.card :=
    Finset.card_le_card (((hG₀ p hp).1).trans (hF p (hPsub hp)).1)
  obtain ⟨P',F',D',hP',hP'sub,hD',hP'size,hF',hT'sub,hT'⟩ :=
    ren_nice_dyadic_degree P₀ B F₀ hP₀ hF₀
  let T' := P'.biUnion F'
  have hPsize' : (P₀.card:ℝ)≤J*P'.card := by
    dsimp only [J]
    exact_mod_cast hP'size.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_mono_right hBcard)))
  have hsize : (P.card:ℝ)≤2*J^2*P'.card := by
    calc
      _ ≤ 2*J*P₀.card := hPsize
      _ ≤ 2*J*(J*P'.card) := mul_le_mul_of_nonneg_left hPsize' (by positivity)
      _ = _ := by ring
  have hFdeg (p : X) (hp : p∈P') : (D:ℝ)≤16*J^2*L*D' := by
    have hp₀ := hP'sub hp
    have hg := hgood p hp₀
    have hpay : ((G₀ p).card:ℝ)≤J*(G p).card := by
      dsimp only [J]
      exact_mod_cast hg.2.2.2.1.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_mono_right (hGcard p hp₀))))
    have hGcap : (G p).card≤2*L*(F₀ p).card := by
      apply ren_parent_union_capacity (G p) T (F₀ p) π (2*L)
        (hg.2.1.trans ((hG₀ p hp₀).1.trans (hF p (hPsub hp₀)).1)) (by rfl)
      intro u hu
      exact (hcap u ((hF₀ p hp₀).2 hu)).le
    have hGcap' : ((G p).card:ℝ)≤2*(L:ℝ)*(2*(D':ℝ)) := by
      exact_mod_cast hGcap.trans (Nat.mul_le_mul_left _ (hF' p hp).2.2.le)
    calc
      _ ≤ 2*J*(G₀ p).card := (hG₀ p hp₀).2.1
      _ ≤ 2*J*(J*(G p).card) := mul_le_mul_of_nonneg_left hpay (by positivity)
      _ ≤ 2*J*(J*(2*(L:ℝ)*(2*(D':ℝ)))) := by gcongr
      _ ≤ _ := by nlinarith [show 0≤J^2*(L:ℝ)*D' by positivity]
  obtain ⟨p,hp⟩ := hP'
  have hTcard : T'.card≤B.card := Finset.card_le_card hT'sub
  have hratio : (T'.card:ℝ)*D≤16*J^2*T.card*D' := by
    calc
      _ ≤ T'.card*(16*J^2*L*D') := mul_le_mul_of_nonneg_left (hFdeg p hp) (Nat.cast_nonneg _)
      _ ≤ B.card*(16*J^2*L*D') := mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard) (by positivity)
      _ = (16*J^2)*((L:ℝ)*B.card)*D' := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hBL
  refine ⟨P',T',F',D',⟨p,hp⟩,hD',hP'sub.trans hPsub,hT'sub.trans hBsub,hsize,?_,hratio,?_⟩
  · intro p hp
    refine ⟨hT' p hp,(hF' p hp).2.1,?_⟩
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ((hF' p hp).1 hu)
    exact Finset.mem_image_of_mem _ ((hG₀ p (hP'sub hp)).1 ((hgood p (hP'sub hp)).2.1 ht))
  · intro p hp V instV H instH K hK hpull hcount
    have hp₀ := hP'sub hp
    have hsub := (hG₀ p hp₀).1
    have hg := hgood p hp₀
    have hct : (((G₀ p).filter H).card:ℝ)≤(2*J*K)*(G₀ p).card := by
      calc
        _ ≤ (((F p).filter H).card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
        _ ≤ _ := hcount
        _ ≤ K*(2*J*(G₀ p).card) := mul_le_mul_of_nonneg_left ((hG₀ p hp₀).2.1) hK
        _ = _ := by ring
    have hh := ren_parent_relative_transfer (G₀ p) (G p) π (L' p) hg.2.1 hg.2.2.1
      hg.2.2.2.1 hg.2.2.2.2 V H (fun t ht => hpull t (hsub (hg.2.1 ht))) (2*J*K) (by positivity) hct
    have hlog : ((Nat.log 2 (G₀ p).card+1:ℕ):ℝ)≤J := by
      dsimp only [J]
      exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right (hGcard p hp₀))
    have hFsize : ((F₀ p).card:ℝ)≤2*(D':ℝ) := by exact_mod_cast (hF' p hp).2.2.le
    calc
      _ ≤ (((F₀ p).filter V).card:ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hF' p hp).1)
      _ ≤ _ := hh
      _ ≤ (2*J*(2*J*K))*(2*(D':ℝ)) := by gcongr
      _ = _ := by ring

end
end Falconer
