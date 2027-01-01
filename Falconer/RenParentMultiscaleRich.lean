import Falconer.RenParentMultiscaleProduct
import Falconer.RenGlobalParentBinByCells
import Falconer.RenLocalParentIncidenceRich

namespace Falconer
noncomputable section
open Classical Finset
variable {X Y Q U : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Q] [DecidableEq U]

set_option maxHeartbeats 1500000 in
/-- Two-scale multiplicative count coherence from the actual original
fine incidence graph. Every coarse edge has an original witness
and every fine local family retains only original fine edges.
The ratio loss is explicitly logarithmic, without hypothesizing
the entire product bound of Proposition 2.13. -/
theorem ren_parent_multiscale_rich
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
      (((P.image parentP).card:ℝ)≤J₀^2*Pc.card) ∧
      (∀ Q₀∈Pc, (((P.filter fun p=>parentP p=Q₀).card:ℝ))≤8*J₀^3*J₁*(Pf Q₀).card) ∧
      (∀ Q₀∈Pc, (Tc.card:ℝ)*(Tf Q₀).card*D≤
        (32*J₀*J₁)*T.card*Dc*(Df Q₀)) ∧
      (∀ Q₀∈Pc, ∀ (V : U → Prop) [DecidablePred V] (H : Y → Prop) [DecidablePred H] (K : ℝ), 0≤K →
        (∀ p∈P, parentP p=Q₀ → ∀ t∈F p, V (parentT t) → H t) →
        (∀ p∈P, parentP p=Q₀ → (((F p).filter H).card:ℝ)≤K*D) →
        (((Fc Q₀).filter V).card:ℝ)≤8*J₀*J₁*K*Dc) ∧
      (∀ Q₀∈Pc, ∀ p∈Pf Q₀, ∀ (H : Y → Prop) [DecidablePred H] (K : ℝ), 0≤K →
        (((F p).filter H).card:ℝ)≤K*D → (((Ff Q₀ p).filter H).card:ℝ)≤8*J₀*J₁*K*Df Q₀) ∧
      (∀ u∈Tc, (renParentFibre T parentT u).card*Tc.card≤2*T.card) ∧
      (∀ Q₀∈Pc, ∀ u∈Fc Q₀,
        (D:ℝ)*(P.filter fun p=>parentP p=Q₀).card≤16*J₀^2*J₁*Dc*
          (renParentFibre (renParentEdges (P.filter fun p=>parentP p=Q₀) T F) (fun z=>parentT z.2) u).card) := by
  dsimp only
  let J₀ : ℝ := (Nat.log 2 T.card+1:ℕ)
  let J₁ : ℝ := (Nat.log 2 (P.card*T.card)+1:ℕ)
  have hJ₀ : 1≤J₀ := by dsimp only [J₀]; push_cast; linarith [show 0≤(Nat.log 2 T.card:ℝ) by positivity]
  have hJ₁ : 1≤J₁ := by dsimp only [J₁]; push_cast; linarith [show 0≤(Nat.log 2 (P.card*T.card):ℝ) by positivity]
  have hDpos : 0<(D:ℝ) := by exact_mod_cast hD
  obtain ⟨Qs,P₀,G₀,B₀,L,hQs,hQsub,hL,hQsize,hB₀sub,hglobal,hcap,hG₀⟩ :=
    ren_global_parent_bin_by_cells P T F parentP parentT D hP hD hF
  let Dmin : ℝ := (D:ℝ)/(2*J₀)
  have hDmin : 0<Dmin := by dsimp [Dmin]; positivity
  have hDmm : Dmin≤D := by
    dsimp [Dmin]
    exact div_le_self hDpos.le (by linarith)
  let localP := P₀
  let localT := fun Q₀ => (localP Q₀).biUnion (G₀ Q₀)
  have hlocP (Q₀ : Q) (hQ : Q₀∈Qs) : localP Q₀⊆P.filter fun p => parentP p=Q₀ :=
    (hG₀ Q₀ hQ).2.1
  have hlocT (Q₀ : Q) (hQ : Q₀∈Qs) : localT Q₀⊆T := by
    intro t ht
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp ht
    have hp₀ := (Finset.mem_filter.mp (hlocP Q₀ hQ hp)).1
    exact (hF p hp₀).1 (((hG₀ Q₀ hQ).2.2.2 p hp).1 ht)
  have hlocB (Q₀ : Q) (hQ : Q₀∈Qs) : (localT Q₀).image parentT⊆B₀ := by
    intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p,hp,ht⟩ := Finset.mem_biUnion.mp ht
    exact ((hG₀ Q₀ hQ).2.2.2 p hp).2.2 (Finset.mem_image_of_mem _ ht)
  have hfam (Q₀ : Q) (hQ : Q₀∈Qs) (p : X) (hp : p∈localP Q₀) :
      G₀ Q₀ p⊆localT Q₀ ∧ Dmin≤(G₀ Q₀ p).card ∧ ((G₀ Q₀ p).card:ℝ)≤D := by
    have hp₀ := (Finset.mem_filter.mp (hlocP Q₀ hQ hp)).1
    refine ⟨fun t ht => Finset.mem_biUnion.mpr ⟨p,hp,ht⟩,?_,?_⟩
    · dsimp [Dmin]
      apply (div_le_iff₀ (by positivity : 0<2*J₀)).mpr
      rw [mul_comm]
      exact ((hG₀ Q₀ hQ).2.2.2 p hp).2.1
    · rw [←(hF p hp₀).2]
      exact_mod_cast Finset.card_le_card ((hG₀ Q₀ hQ).2.2.2 p hp).1
  let good := fun (Q₀ : Q) (B : Finset U) (P' : Finset X) (F' : X → Finset Y) (D' : ℕ) =>
      B.Nonempty ∧ B⊆(localT Q₀).image parentT ∧ P'.Nonempty ∧ P'⊆localP Q₀ ∧ 0<D' ∧
      (∀ p∈P', F' p⊆G₀ Q₀ p ∧ (F' p).card=D' ∧ (F' p).image parentT⊆B) ∧
      (D:ℝ)≤8*J₀*J₁*D' ∧
      (((P.filter fun p=>parentP p=Q₀).card:ℝ))≤8*J₀^3*J₁*P'.card ∧
      (∀ (V : U → Prop) [DecidablePred V] (H : Y → Prop) [DecidablePred H] (K : ℝ), 0≤K →
        (∀ p∈P, parentP p=Q₀ → ∀ t∈F p, V (parentT t) → H t) →
        (∀ p∈P, parentP p=Q₀ → (((F p).filter H).card:ℝ)≤K*D) →
        (((B.filter V).card:ℝ))≤4*J₀*J₁*K*B.card) ∧
      (∀ u∈B, (D:ℝ)*(P.filter fun p=>parentP p=Q₀).card≤8*J₀^2*J₁*B.card*
        (renParentFibre (renParentEdges (P.filter fun p=>parentP p=Q₀) T F) (fun z=>parentT z.2) u).card)
  have hex (Q₀ : Q) : ∃ B P' F' D', Q₀∈Qs → good Q₀ B P' F' D' := by
    by_cases hQ : Q₀∈Qs
    · have hloc : (localP Q₀).Nonempty := (hG₀ Q₀ hQ).1
      obtain ⟨P',G,B,hP',hPsub,hB,hBsub,hPsize,hG,hprof,hrich⟩ :=
        ren_local_parent_incidence_rich (localP Q₀) (localT Q₀) (G₀ Q₀) parentT hloc Dmin D hDmin hDmm (hfam Q₀ hQ)
      let E := renParentEdges (localP Q₀) (localT Q₀) (G₀ Q₀)
      let J : ℝ := (Nat.log 2 E.card+1:ℕ)
      have hEcard : E.card≤P.card*T.card := by
        calc
          _ ≤ ((localP Q₀) ×ˢ (localT Q₀)).card := Finset.card_filter_le _ _
          _ = (localP Q₀).card*(localT Q₀).card := Finset.card_product _ _
          _ ≤ _ := Nat.mul_le_mul (Finset.card_le_card ((hlocP Q₀ hQ).trans (Finset.filter_subset _ _)))
            (Finset.card_le_card (hlocT Q₀ hQ))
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
        exact ⟨Finset.card_pos.mp hpos,(hG p hp).1.trans (hfam Q₀ hQ p hp').1⟩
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
      have hPpay : (((P.filter fun p=>parentP p=Q₀).card:ℝ))≤8*J₀^3*J₁*P''.card := by
        have hDmin' : Dmin*(2*J₀)=D := by dsimp [Dmin]; field_simp
        have hP1 : ((localP Q₀).card:ℝ)≤4*J₀*J₁*P'.card := by
          apply le_of_mul_le_mul_right _ hDpos
          have h := mul_le_mul_of_nonneg_right hPsize (by positivity : 0≤2*J₀)
          calc
            _ = ((localP Q₀).card:ℝ)*Dmin*(2*J₀) := by rw [mul_assoc,hDmin']
            _ ≤ _ := h
            _ ≤ 2*J₁*D*(P'.card:ℝ)*(2*J₀) := by gcongr
            _ = _ := by ring
        have hTcard : (localT Q₀).card≤T.card := Finset.card_le_card (hlocT Q₀ hQ)
        have hP2 : (P'.card:ℝ)≤J₀*P''.card := by
          dsimp only [J₀]
          exact_mod_cast hP''size.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_mono_right hTcard)))
        calc
          _ ≤ 2*J₀*(localP Q₀).card := (hG₀ Q₀ hQ).2.2.1
          _ ≤ 2*J₀*(4*J₀*J₁*P'.card) := mul_le_mul_of_nonneg_left hP1 (by positivity)
          _ ≤ 2*J₀*(4*J₀*J₁*(J₀*P''.card)) := by gcongr
          _ = _ := by ring
      refine ⟨B,P'',F'',D'',fun _ => ⟨hB,hBsub,hP'',hP''sub.trans hPsub,hD'',?_,hDpay,hPpay,?_,?_⟩⟩
      · intro z hz
        refine ⟨(hF'' z hz).1.trans ((hG z (hP''sub hz)).1),(hF'' z hz).2.1,?_⟩
        intro u hu
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        exact (hG z (hP''sub hz)).2.2 (Finset.mem_image_of_mem _ ((hF'' z hz).1 hv))
      · intro V instV H instH K hK hpull htest
        have hpull' : ∀ z∈E, V (parentT z.2) → H z.2 := by
          intro z hz hV
          obtain ⟨hx,ht⟩ := Finset.mem_filter.mp hz
          have hp := (Finset.mem_product.mp hx).1
          obtain ⟨hpP,hpQ⟩ := Finset.mem_filter.mp (hlocP Q₀ hQ hp)
          exact hpull z.1 hpP hpQ z.2 (((hG₀ Q₀ hQ).2.2.2 z.1 hp).1 ht) hV
        have hEcount : E.card = ∑ p∈localP Q₀,(G₀ Q₀ p).card :=
          renParentEdges_card _ _ _ (fun p hp => (hfam Q₀ hQ p hp).1)
        have hElo : ((localP Q₀).card:ℝ)*Dmin≤E.card := by
          calc
            _ = ∑ _p∈localP Q₀,Dmin := by simp
            _ ≤ ∑ p∈localP Q₀,((G₀ Q₀ p).card:ℝ) := Finset.sum_le_sum fun p hp => (hfam Q₀ hQ p hp).2.1
            _ = _ := by exact_mod_cast hEcount.symm
        have hcount : ((E.filter fun z => H z.2).card:ℝ)≤(2*J₀*K)*E.card := by
          have he : E.filter (fun z => H z.2)=renParentEdges (localP Q₀) (localT Q₀) (fun p => (G₀ Q₀ p).filter H) := by
            ext z
            simp only [E,renParentEdges,Finset.mem_filter]
            tauto
          rw [he,renParentEdges_card _ _ _ (fun p hp => (Finset.filter_subset _ _).trans (hfam Q₀ hQ p hp).1)]
          push_cast
          calc
            _ ≤ ∑ p∈localP Q₀,(((F p).filter H).card:ℝ) := by
              apply Finset.sum_le_sum
              intro p hp
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ ((hG₀ Q₀ hQ).2.2.2 p hp).1)
            _ ≤ ∑ _p∈localP Q₀,K*D := by
              apply Finset.sum_le_sum
              intro p hp
              obtain ⟨hpP,hpQ⟩ := Finset.mem_filter.mp (hlocP Q₀ hQ hp)
              exact htest p hpP hpQ
            _ = (2*J₀*K)*(((localP Q₀).card:ℝ)*Dmin) := by
              simp only [Finset.sum_const,nsmul_eq_mul]
              dsimp [Dmin]
              field_simp
              <;> ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hElo (by positivity)
        have hh := hprof V (fun z=>H z.2) (2*J₀*K) (by positivity) hpull' hcount
        calc
          _ ≤ _ := hh
          _ ≤ 2*J₁*(2*J₀*K)*B.card := by gcongr
          _ = _ := by ring
      · intro u hu
        let Eorig := renParentEdges (P.filter fun p=>parentP p=Q₀) T F
        have hEcount : E.card=∑ p∈localP Q₀,(G₀ Q₀ p).card :=
          renParentEdges_card _ _ _ (fun p hp => (hfam Q₀ hQ p hp).1)
        have hElo : ((localP Q₀).card:ℝ)*Dmin≤E.card := by
          calc
            _ = ∑ _p∈localP Q₀,Dmin := by simp
            _ ≤ ∑ p∈localP Q₀,((G₀ Q₀ p).card:ℝ) := Finset.sum_le_sum fun p hp => (hfam Q₀ hQ p hp).2.1
            _ = _ := by exact_mod_cast hEcount.symm
        have hEsub : E⊆Eorig := by
          intro z hz
          obtain ⟨hzPT,hzF⟩ := Finset.mem_filter.mp hz
          obtain ⟨hzP,hzT⟩ := Finset.mem_product.mp hzPT
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hlocP Q₀ hQ hzP,hlocT Q₀ hQ hzT⟩,((hG₀ Q₀ hQ).2.2.2 z.1 hzP).1 hzF⟩
        have hct : ((renParentFibre E (fun z=>parentT z.2) u).card:ℝ)≤
          (renParentFibre Eorig (fun z=>parentT z.2) u).card := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hEsub)
        have hrich' : (E.card:ℝ)≤2*J*B.card*(renParentFibre E (fun z=>parentT z.2) u).card := by
          dsimp only [J]; exact_mod_cast hrich u hu
        have hDmin' : Dmin*(2*J₀)=D := by dsimp [Dmin]; field_simp
        calc
          _ ≤ D*(2*J₀*(localP Q₀).card) :=
            mul_le_mul_of_nonneg_left (hG₀ Q₀ hQ).2.2.1 hDpos.le
          _ = (4*J₀^2)*(((localP Q₀).card:ℝ)*Dmin) := by rw [←hDmin']; ring
          _ ≤ (4*J₀^2)*E.card := mul_le_mul_of_nonneg_left hElo (by positivity)
          _ ≤ (4*J₀^2)*(2*J*B.card*(renParentFibre E (fun z=>parentT z.2) u).card) :=
            mul_le_mul_of_nonneg_left hrich' (by positivity)
          _ ≤ (4*J₀^2)*(2*J₁*B.card*(renParentFibre Eorig (fun z=>parentT z.2) u).card) := by gcongr
          _ = _ := by ring

    · exact ⟨∅,∅,fun _=>∅,0,fun h => (hQ h).elim⟩
  choose B Pf Ff Df hgood using hex
  have hB (Q₀ : Q) (hQ : Q₀∈Qs) : (B Q₀).Nonempty ∧ B Q₀⊆B₀ :=
    ⟨(hgood Q₀ hQ).1,(hgood Q₀ hQ).2.1.trans (hlocB Q₀ hQ)⟩
  obtain ⟨Pc,Fc,Dc,hPc,hPcsub,hDc,hPcsize,hFc,hTcsub,hTc⟩ :=
    ren_nice_dyadic_degree Qs B₀ B hQs hB
  let Tc := Pc.biUnion Fc
  let Tf := fun Q₀ => (Pf Q₀).biUnion (Ff Q₀)
  refine ⟨Pc,Tc,Fc,Dc,Pf,Tf,Ff,Df,hPc,hDc,?_,hTcsub.trans hB₀sub,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hPcsub.trans hQsub
  · intro Q₀ hQ
    refine ⟨hTc _ hQ,(hFc _ hQ).2.1,?_⟩
    intro u hu
    have hh := (hgood Q₀ (hPcsub hQ)).2.1 ((hFc _ hQ).1 hu)
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨z,hz,ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hz₀,he⟩ := Finset.mem_filter.mp (hlocP Q₀ (hPcsub hQ) hz)
    exact ⟨z,hz₀,t,((hG₀ Q₀ (hPcsub hQ)).2.2.2 z hz).1 ht,he,rfl⟩
  · intro Q₀ hQ
    have hg := hgood Q₀ (hPcsub hQ)
    refine ⟨hg.2.2.1,hg.2.2.2.2.1,rfl,?_⟩
    intro p hp
    have hp' := hg.2.2.2.1 hp
    obtain ⟨hp₀,hpQ⟩ := Finset.mem_filter.mp (hlocP Q₀ (hPcsub hQ) hp')
    have hf := hg.2.2.2.2.2.1 p hp
    exact ⟨hp₀,hpQ,hf.1.trans ((hG₀ Q₀ (hPcsub hQ)).2.2.2 p hp').1,hf.2.1⟩
  · have hB₀card : B₀.card≤T.card := (Finset.card_le_card hB₀sub).trans Finset.card_image_le
    have hQpay : (Qs.card:ℝ)≤J₀*Pc.card := by
      dsimp only [J₀]
      exact_mod_cast hPcsize.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.log_mono_right hB₀card)))
    calc
      _ ≤ J₀*Qs.card := hQsize
      _ ≤ J₀*(J₀*Pc.card) := mul_le_mul_of_nonneg_left hQpay (by positivity)
      _ = _ := by ring
  · intro Q₀ hQ
    exact (hgood Q₀ (hPcsub hQ)).2.2.2.2.2.2.2.1
  · intro Q₀ hQ
    have hg := hgood Q₀ (hPcsub hQ)
    have hfsub : Tf Q₀⊆T := by
      intro u hu
      obtain ⟨p,hp,hu⟩ := Finset.mem_biUnion.mp hu
      have hp' := hg.2.2.2.1 hp
      obtain ⟨hp₀,hpQ⟩ := Finset.mem_filter.mp (hlocP Q₀ (hPcsub hQ) hp')
      exact (hF p hp₀).1 (((hG₀ Q₀ (hPcsub hQ)).2.2.2 p hp').1 ((hg.2.2.2.2.2.1 p hp).1 hu))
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
    have hDpay := hg.2.2.2.2.2.2.1
    calc
      _ ≤ 4*(T.card:ℝ)*Dc*D := mul_le_mul_of_nonneg_right hloc hDpos.le
      _ ≤ 4*(T.card:ℝ)*Dc*(8*J₀*J₁*Df Q₀) := mul_le_mul_of_nonneg_left hDpay (by positivity)
      _ = _ := by ring

  · intro Q₀ hQ V instV H instH K hK hpull htest
    have hh := (hgood Q₀ (hPcsub hQ)).2.2.2.2.2.2.2.2.1 V H K hK hpull htest
    have hsub : (((Fc Q₀).filter V).card:ℝ)≤((B Q₀).filter V).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hFc Q₀ hQ).1)
    have hsize : ((B Q₀).card:ℝ)≤2*(Dc:ℝ) := by exact_mod_cast (hFc Q₀ hQ).2.2.le
    calc
      _ ≤ _ := hsub
      _ ≤ _ := hh
      _ ≤ (4*J₀*J₁*K)*(2*(Dc:ℝ)) := mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by ring
  · intro Q₀ hQ p hp H instH K hK htest
    have hg := hgood Q₀ (hPcsub hQ)
    have hp' := hg.2.2.2.1 hp
    have hsub := (hg.2.2.2.2.2.1 p hp).1.trans ((hG₀ Q₀ (hPcsub hQ)).2.2.2 p hp').1
    calc
      _ ≤ (((F p).filter H).card:ℝ)  := by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ ≤ _ := htest
      _ ≤ K*(8*J₀*J₁*Df Q₀) := mul_le_mul_of_nonneg_left hg.2.2.2.2.2.2.1 hK
      _ = _ := by ring

  · intro u hu
    calc
      _ ≤ 2*L*Tc.card := Nat.mul_le_mul_right _ (hcap u (hTcsub hu)).le
      _ ≤ 2*L*B₀.card := Nat.mul_le_mul_left _ (Finset.card_le_card hTcsub)
      _ = 2*(L*B₀.card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hglobal
  · intro Q₀ hQ u hu
    have hh := (hgood Q₀ (hPcsub hQ)).2.2.2.2.2.2.2.2.2 u ((hFc Q₀ hQ).1 hu)
    have hsize : ((B Q₀).card:ℝ)≤2*(Dc:ℝ) := by exact_mod_cast (hFc Q₀ hQ).2.2.le
    exact hh.trans (by
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity : 0≤8*J₀^2*J₁))
        (Nat.cast_nonneg (renParentFibre (renParentEdges (P.filter fun p=>parentP p=Q₀) T F) (fun z=>parentT z.2) u).card)
      exact h.trans_eq (by ring))

end
end Falconer
