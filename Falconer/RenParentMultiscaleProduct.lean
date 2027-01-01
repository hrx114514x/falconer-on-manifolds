import Falconer.RenGlobalParentIncidenceBin
import Falconer.RenLocalParentIncidenceRefine
import Falconer.RenNiceDegree

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y Q U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Q] [DecidableEq U]

/-- Exact fiber-capacity estimate on the retained union, not on a
newly assigned family. -/
theorem ren_parent_union_capacity (S T : Finset Y) (B : Finset U) (π : Y → U) (L : ℕ)
    (hS : S⊆T) (hB : S.image π⊆B)
    (hcap : ∀ u∈B, (renParentFibre T π u).card≤L) :
    S.card≤L*B.card := by
  calc
    _ = ∑ u∈S.image π,(renParentFibre S π u).card := Finset.card_eq_sum_card_image π S
    _ ≤ ∑ u∈S.image π,(renParentFibre T π u).card := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.card_le_card (Finset.filter_subset_filter _ hS)
    _ ≤ ∑ u∈B,(renParentFibre T π u).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => Nat.zero_le _)
    _ ≤ ∑ _u∈B,L := Finset.sum_le_sum hcap
    _ = _ := by simp [Nat.mul_comm]

set_option maxHeartbeats 1500000 in
/-- Two-scale multiplicative count coherence from the actual original
fine incidence graph. Every coarse edge has an original witness
and every fine local family retains only original fine edges.
The ratio loss is explicitly logarithmic, without hypothesizing
the entire product bound of Proposition 2.13. -/
theorem ren_parent_multiscale_product
    (P : Finset X) (T : Finset Y) (F : X → Finset Y)
    (parentP : X → Q) (parentT : Y → U) (D : ℕ)
    (hP : P.Nonempty) (hD : 0<D)
    (hF : ∀ p∈P, F p⊆T ∧ (F p).card=D) :
    let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
    let J₁ : ℝ := (Nat.log 2 (P.card*T.card)+1:ℕ)
    ∃ (Pc : Finset Q) (Tc : Finset U) (Fc : Q → Finset U) (Dc : ℕ)
      (Pf : Q → Finset X) (Tf : Q → Finset Y) (Ff : Q → X → Finset Y) (Df : Q → ℕ),
      Pc.Nonempty ∧ 0<Dc ∧ Pc⊆P.image parentP ∧ Tc⊆T.image parentT ∧
      (∀ Q₀∈Pc, Fc Q₀⊆Tc ∧ (Fc Q₀).card=Dc ∧
        ∀ u∈Fc Q₀, ∃ p∈P, ∃ t∈F p, parentP p=Q₀ ∧ parentT t=u) ∧
      (∀ Q₀∈Pc, (Pf Q₀).Nonempty ∧ 0<Df Q₀ ∧ Tf Q₀=(Pf Q₀).biUnion (Ff Q₀) ∧
        ∀ p∈Pf Q₀, p∈P ∧ parentP p=Q₀ ∧ Ff Q₀ p⊆F p ∧ (Ff Q₀ p).card=Df Q₀) ∧
      (∀ Q₀∈Pc, (Tc.card:ℝ)*(Tf Q₀).card*D≤
        (32*J₀*J₁)*T.card*Dc*(Df Q₀)) := by
  dsimp only
  let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
  let J₁ : ℝ := (Nat.log 2 (P.card*T.card)+1:ℕ)
  have hJ₀ : 1≤J₀ := by dsimp only [J₀]; push_cast; linarith [show 0≤(Nat.log 2 T.card:ℝ) by positivity]
  have hJ₁ : 1≤J₁ := by dsimp only [J₁]; push_cast; linarith [show 0≤(Nat.log 2 (P.card*T.card):ℝ) by positivity]
  have hDpos : 0<(D:ℝ) := by exact_mod_cast hD
  obtain ⟨P₀,G₀,B₀,L,hP₀,hP₀sub,hL,hP₀size,hB₀sub,hglobal,hcap,hG₀⟩ :=
    ren_global_parent_incidence_bin P T F parentT D hP hD hF
  let Qs := P₀.image parentP
  have hQs : Qs.Nonempty := hP₀.image _
  let Dmin : ℝ := (D:ℝ)/(2*J₀)
  have hDmin : 0<Dmin := by dsimp [Dmin]; positivity
  have hDmm : Dmin≤D := by
    dsimp [Dmin]
    exact div_le_self hDpos.le (by linarith)
  let localP := fun Q₀ => P₀.filter fun p => parentP p=Q₀
  let localT := fun Q₀ => (localP Q₀).biUnion G₀
  have hlocP (Q₀ : Q) : localP Q₀⊆P₀ := Finset.filter_subset _ _
  have hlocT (Q₀ : Q) : localT Q₀⊆T := by
    intro t ht
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp ht
    have hp₀ := hlocP Q₀ hp
    exact (hF p (hP₀sub hp₀)).1 ((hG₀ p hp₀).1 ht)
  have hlocB (Q₀ : Q) : (localT Q₀).image parentT⊆B₀ := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp ht
    exact (hG₀ p (hlocP Q₀ hp)).2.2 (Finset.mem_image_of_mem _ ht)
  have hfam (Q₀ : Q) (p : X) (hp : p∈localP Q₀) :
      G₀ p⊆localT Q₀ ∧ Dmin≤(G₀ p).card ∧ ((G₀ p).card:ℝ)≤D := by
    have hp₀ := hlocP Q₀ hp
    refine ⟨fun t ht => Finset.mem_biUnion.mpr ⟨p,hp,ht⟩,?_,?_⟩
    · dsimp [Dmin]
      apply (div_le_iff₀ (by positivity : 0<2*J₀)).mpr
      rw [mul_comm]
      exact (hG₀ p hp₀).2.1
    · rw [←(hF p (hP₀sub hp₀)).2]
      exact_mod_cast Finset.card_le_card (hG₀ p hp₀).1
  let good := fun (Q₀ : Q) (B : Finset U) (P' : Finset X) (F' : X → Finset Y) (D' : ℕ) =>
      B.Nonempty ∧ B⊆(localT Q₀).image parentT ∧ P'.Nonempty ∧ P'⊆localP Q₀ ∧ 0<D' ∧
      (∀ p∈P', F' p⊆G₀ p ∧ (F' p).card=D' ∧ (F' p).image parentT⊆B) ∧
      (D:ℝ)≤8*J₀*J₁*D'
  have hex (Q₀ : Q) : ∃ B P' F' D', Q₀∈Qs → good Q₀ B P' F' D' := by
    by_cases hQ : Q₀∈Qs
    · obtain ⟨p,hp,hpeq⟩ := Finset.mem_image.mp hQ
      have hloc : (localP Q₀).Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hpeq⟩⟩
      obtain ⟨P',G,B,hP',hPsub,hB,hBsub,hPsize,hG,hprof⟩ :=
        ren_local_parent_incidence_refine (localP Q₀) (localT Q₀) G₀ parentT hloc Dmin D hDmin hDmm (hfam Q₀)
      let E := renParentEdges (localP Q₀) (localT Q₀) G₀
      let J : ℝ := (Nat.log 2 E.card+1:ℕ)
      have hEcard : E.card≤P.card*T.card := by
        calc
          _ ≤ ((localP Q₀) ×ˢ (localT Q₀)).card := Finset.card_filter_le _ _
          _ = (localP Q₀).card*(localT Q₀).card := Finset.card_product _ _
          _ ≤ _ := Nat.mul_le_mul (Finset.card_le_card ((hlocP Q₀).trans hP₀sub))
            (Finset.card_le_card (hlocT Q₀))
      have hJ : J≤J₁ := by
        dsimp only [J,J₁]
        exact_mod_cast Nat.succ_le_succ (Nat.log_mono_right hEcard)
      have hJpos : 0<J := by dsimp only [J]; positivity
      have hG' (p : X) (hp : p∈P') : (G p).Nonempty ∧ G p⊆localT Q₀ := by
        have hp' := hPsub hp
        have hlo := (hG p hp).2.1
        have hpos : 0<(G p).card := by
          by_contra! h
          rw [Nat.le_zero.mp h,Nat.cast_zero,mul_zero] at hlo
          exact (not_le_of_gt hDmin) hlo
        exact ⟨Finset.card_pos.mp hpos,(hG p hp).1.trans (hfam Q₀ p hp').1⟩
      obtain ⟨P'',F'',D'',hP'',hP''sub,hD'',hP''size,hF'',hTsub,hTcc⟩ :=
        ren_nice_dyadic_degree P' (localT Q₀) G hP' hG'
      have hDpay : (D:ℝ)≤8*J₀*J₁*D'' := by
        obtain ⟨z,hz⟩ := hP''
        have h1 := (hG z (hP''sub hz)).2.1
        have h2 : ((G z).card:ℝ)≤2*(D'':ℝ) := by exact_mod_cast (hF'' z hz).2.2.le
        have h3 : Dmin≤4*J₁*D'' := by
          calc
            _ ≤ _ := h1
            _ ≤ 2*J*(2*(D'':ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ 2*J₁*(2*(D'':ℝ)) := by gcongr
            _ = _ := by ring
        have h := mul_le_mul_of_nonneg_right h3 (by positivity : 0≤2*J₀)
        have he : Dmin*(2*J₀)=D := by dsimp [Dmin]; field_simp
        rw [he] at h
        exact h.trans_eq (by ring)
      refine ⟨B,P'',F'',D'',fun _ => ⟨hB,hBsub,hP'',hP''sub.trans hPsub,hD'',?_,hDpay⟩⟩
      intro z hz
      refine ⟨(hF'' z hz).1.trans ((hG z (hP''sub hz)).1),(hF'' z hz).2.1,?_⟩
      intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact (hG z (hP''sub hz)).2.2 (Finset.mem_image_of_mem _ ((hF'' z hz).1 hv))
    · exact ⟨∅,∅,fun _=>∅,0,fun h => (hQ h).elim⟩
  choose B Pf Ff Df hgood using hex
  have hB (Q₀ : Q) (hQ : Q₀∈Qs) : (B Q₀).Nonempty ∧ B Q₀⊆B₀ :=
    ⟨(hgood Q₀ hQ).1,(hgood Q₀ hQ).2.1.trans (hlocB Q₀)⟩
  obtain ⟨Pc,Fc,Dc,hPc,hPcsub,hDc,hPcsize,hFc,hTcsub,hTc⟩ :=
    ren_nice_dyadic_degree Qs B₀ B hQs hB
  let Tc := Pc.biUnion Fc
  let Tf := fun Q₀ => (Pf Q₀).biUnion (Ff Q₀)
  refine ⟨Pc,Tc,Fc,Dc,Pf,Tf,Ff,Df,hPc,hDc,?_,hTcsub.trans hB₀sub,?_,?_,?_⟩
  · intro Q₀ hQ
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp (hPcsub hQ)
    exact Finset.mem_image.mpr ⟨z,hP₀sub hz,rfl⟩
  · intro Q₀ hQ
    refine ⟨hTc _ hQ,(hFc _ hQ).2.1,?_⟩
    intro u hu
    have hh := (hgood Q₀ (hPcsub hQ)).2.1 ((hFc _ hQ).1 hu)
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨z,hz,ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hz₀,he⟩ := Finset.mem_filter.mp hz
    exact ⟨z,hP₀sub hz₀,t,(hG₀ z hz₀).1 ht,he,rfl⟩
  · intro Q₀ hQ
    have hg := hgood Q₀ (hPcsub hQ)
    refine ⟨hg.2.2.1,hg.2.2.2.2.1,rfl,?_⟩
    intro p hp
    have hp' := hg.2.2.2.1 hp
    obtain ⟨hp₀,hpQ⟩ := Finset.mem_filter.mp hp'
    have hf := hg.2.2.2.2.2.1 p hp
    exact ⟨hP₀sub hp₀,hpQ,hf.1.trans (hG₀ p hp₀).1,hf.2.1⟩
  · intro Q₀ hQ
    have hg := hgood Q₀ (hPcsub hQ)
    have hfsub : Tf Q₀⊆T := by
      intro u hu
      obtain ⟨p,hp,hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hp₀,hpQ⟩ := Finset.mem_filter.mp (hg.2.2.2.1 hp)
      exact (hF p (hP₀sub hp₀)).1 ((hG₀ p hp₀).1 ((hg.2.2.2.2.2.1 p hp).1 hu))
    have hfB : (Tf Q₀).image parentT⊆B Q₀ := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨p,hp,hv⟩ := Finset.mem_biUnion.mp hv
      exact (hg.2.2.2.2.2.1 p hp).2.2 (Finset.mem_image_of_mem _ hv)
    have hcapQ : (Tf Q₀).card≤2*L*(B Q₀).card :=
      ren_parent_union_capacity _ T _ parentT (2*L) hfsub hfB
        (fun u hu => (hcap u ((hB _ (hPcsub hQ)).2 hu)).le)
    have hC : Tc.card≤B₀.card := Finset.card_le_card hTcsub
    have hBc : (B Q₀).card≤2*Dc := (hFc _ hQ).2.2.le
    have hfC : (Tf Q₀).card≤2*L*(2*Dc) := hcapQ.trans (Nat.mul_le_mul_left _ hBc)
    have hloc : (Tc.card:ℝ)*(Tf Q₀).card≤4*(T.card:ℝ)*Dc := by
      calc
        _ ≤ (B₀.card:ℝ)*(2*(L:ℝ)*(2*(Dc:ℝ))) := by
          exact mul_le_mul (by exact_mod_cast hC) (by exact_mod_cast hfC)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = 4*((L:ℝ)*B₀.card)*Dc := by ring
        _ ≤ _ := by gcongr; exact_mod_cast hglobal
    have hDpay := hg.2.2.2.2.2.2
    calc
      _ ≤ 4*(T.card:ℝ)*Dc*D := mul_le_mul_of_nonneg_right hloc hDpos.le
      _ ≤ 4*(T.card:ℝ)*Dc*(8*J₀*J₁*Df Q₀) := mul_le_mul_of_nonneg_left hDpay (by positivity)
      _ = _ := by ring

end
end Falconer
