import Falconer.RenBranchSuffixContact

namespace Falconer
noncomputable section
open Classical Finset
open scoped BigOperators

/-- Envelope has the same upper step bound as the underlying path. -/
theorem renBranchSuffixMin_step (N : ℕ) (g : ℕ→ℝ) (D : ℝ) (hD : 0≤D)
    (hstep : ∀ i < N,g (i+1)≤g i+D) (i : ℕ) (hi : i < N) :
    renBranchSuffixMin N g (i+1)≤renBranchSuffixMin N g i+D := by
  by_cases hinc : renBranchSuffixMin N g i<renBranchSuffixMin N g (i+1)
  · rw [renBranchSuffixMin_contact_of_increase N g i hi hinc]
    exact (renBranchSuffixMin_le N g (i+1) (i+1) le_rfl (by omega)).trans (hstep i hi)
  · linarith

theorem renBranchSuffixMin_Lip (N : ℕ) (g : ℕ→ℝ) (D : ℝ) (hD : 0≤D)
    (hstep : ∀ i < N,g (i+1)≤g i+D) (a b : ℕ) (hab : a≤b) (hb : b≤N) :
    renBranchSuffixMin N g b-renBranchSuffixMin N g a≤D*((b:ℝ)-a) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
  have hh (k : ℕ) (hk : a+k≤N) :
      renBranchSuffixMin N g (a+k)-renBranchSuffixMin N g a≤D*(k:ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have h₁ := ih (by omega)
        have h₂ := renBranchSuffixMin_step N g D hD hstep (a+k) (by omega)
        push_cast
        rw [Nat.add_succ]
        linarith
  have H := hh k hb
  push_cast
  linarith only [H]

/-- Transfer a chord's approximate linearity to a genuine retained
subinterval. The loss is four times the original absolute deviation. -/
theorem renBranch_linear_subinterval (f : ℕ→ℝ) (a b u v : ℕ) (s E : ℝ)
    (hau : a≤u) (huv : u<v) (hvb : v≤b) (hE : 0≤E)
    (hLin : ∀ x:ℕ,a ≤ x → x≤b → |f x-f a-s*((x:ℝ)-a)|≤E) :
    ∀ x:ℕ,u ≤ x → x≤v →
      |f x-f u-((f v-f u)/((v:ℝ)-u))*((x:ℝ)-u)|≤4*E := by
  intro x hux hxv
  let t := (f v-f u)/((v:ℝ)-u)
  have hvu : 0<(v:ℝ)-u := sub_pos.mpr (by exact_mod_cast huv)
  have hU := hLin u hau (huv.le.trans hvb)
  have hV := hLin v (hau.trans huv.le) hvb
  have hX := hLin x (hau.trans hux) (hxv.trans hvb)
  have hdiff : |(t-s)*((v:ℝ)-u)|≤2*E := by
    have he : (t-s)*((v:ℝ)-u)=(f v-f a-s*((v:ℝ)-a))-(f u-f a-s*((u:ℝ)-a)) := by
      unfold t
      field_simp [hvu.ne'] <;> ring
    rw [he]
    exact (abs_sub _ _).trans (by linarith)
  have hsmall : |(t-s)*((x:ℝ)-u)|≤2*E := by
    rw [abs_mul,abs_of_nonneg (show 0≤(x:ℝ)-u from sub_nonneg.mpr (by exact_mod_cast hux))]
    rw [abs_mul,abs_of_pos hvu] at hdiff
    have hh : (x:ℝ)-u≤(v:ℝ)-u := sub_le_sub_right (by exact_mod_cast hxv) _
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans hdiff
  change |f x-f u-t*((x:ℝ)-u)|≤_
  rw [show f x-f u-t*((x:ℝ)-u)=(f x-f a-s*((x:ℝ)-a))-(f u-f a-s*((u:ℝ)-a))-(t-s)*((x:ℝ)-u) by ring]
  have hh := abs_sub (f x-f a-s*((x:ℝ)-a)) (f u-f a-s*((u:ℝ)-a))
  exact (abs_sub _ _).trans (by linarith only [hh,hU,hX,hsmall])

/-- On a long nearly-linear original block with substantial envelope
rise, there is a positive-length, strictly higher-slope regular
contact subinterval; its exact endpoints control adjacent gaps. -/
theorem renBranch_high_contact_block (N : ℕ) (f : ℕ→ℝ) (a b : ℕ)
    (D q ρ E s : ℝ) (hD : 0<D) (hq : 0≤q) (hρ : 0<ρ) (hE : 0≤E)
    (hab : a<b) (hb : b≤N) (hlong : 2*D<ρ*((b:ℝ)-a))
    (hLip : ∀ i j:ℕ,i ≤ j → 0≤f j-f i ∧ f j-f i≤D*((j:ℝ)-i))
    (hLin : ∀ x:ℕ,a ≤ x → x≤b → |f x-f a-s*((x:ℝ)-a)|≤E)
    (hrise : ρ*((b:ℝ)-a)≤renBranchSuffixMin N (fun i=>f i-q*i) b-
      renBranchSuffixMin N (fun i=>f i-q*i) a) :
    ∃ u v, a≤u ∧ u<v ∧ v<b ∧
      ρ*((b:ℝ)-a)/(2*D)≤(v:ℝ)-u ∧
      q+ρ/2≤(f v-f u)/((v:ℝ)-u) ∧
      renBranchSuffixMin N (fun i=>f i-q*i) u=f u-q*u ∧
      renBranchSuffixMin N (fun i=>f i-q*i) v=f v-q*v ∧
      ∀ x:ℕ,u ≤ x → x≤v → |f x-f u-((f v-f u)/((v:ℝ)-u))*((x:ℝ)-u)|≤
        (8*D*E/(ρ*((b:ℝ)-a)))*((v:ℝ)-u) := by
  let g := fun i:ℕ=>f i-q*i
  have hstep : ∀ i < N,g (i+1)≤g i+D := by
    intro i hi
    have h := (hLip i (i+1) (by omega)).2
    dsimp [g]
    push_cast at h ⊢
    linarith
  have hr : D<renBranchSuffixMin N g b-renBranchSuffixMin N g a := by
    exact (by linarith : D<ρ*((b:ℝ)-a)).trans_le hrise
  obtain ⟨u,v,hau,huv,hvb,huc,hvc,hdiff⟩ := renBranchSuffixMin_two_contacts N g a b D hab hb hD.le hstep hr
  change ρ*((b:ℝ)-a)≤renBranchSuffixMin N g b-renBranchSuffixMin N g a at hrise
  have hDhalf : D≤ρ*((b:ℝ)-a)/2 := (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa [mul_comm] using hlong.le)
  have h1 : (ρ/2)*((b:ℝ)-a)≤g v-g u := by
    calc
      _ = ρ*((b:ℝ)-a)-(ρ*((b:ℝ)-a)/2) := by ring
      _ ≤ ρ*((b:ℝ)-a)-D := sub_le_sub_left hDhalf _
      _ ≤ _ := (sub_le_sub_right hrise D).trans hdiff
  have hspan : 0<(v:ℝ)-u := sub_pos.mpr (by exact_mod_cast huv)
  have hsmall : (v:ℝ)-u≤(b:ℝ)-a := by
    linarith only [show (v:ℝ)≤b by exact_mod_cast hvb.le,show (a:ℝ)≤u by exact_mod_cast hau]
  have hbound : g v-g u≤D*((v:ℝ)-u) := by
    have hh := (hLip u v huv.le).2
    unfold g
    have hq' := mul_nonneg hq hspan.le
    nlinarith only [hh,hq']
  have hlen : ρ*((b:ℝ)-a)/(2*D)≤(v:ℝ)-u := by
    apply (div_le_iff₀ (by positivity : 0<2*D)).mpr
    calc
      _ = 2*((ρ/2)*((b:ℝ)-a)) := by ring
      _ ≤ 2*(g v-g u) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2*(D*((v:ℝ)-u)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = _ := by ring
  have hslope : q+ρ/2≤(f v-f u)/((v:ℝ)-u) := by
    apply (le_div_iff₀ hspan).mpr
    have hh := mul_le_mul_of_nonneg_left hsmall (show 0≤ρ/2 by positivity)
    unfold g at h1
    linarith only [h1,hh]
  refine ⟨u,v,hau,huv,hvb,hlen,hslope,huc,hvc,?_⟩
  intro x hux hxv
  have H := renBranch_linear_subinterval f a b u v s E hau huv hvb.le hE hLin x hux hxv
  apply H.trans
  have hden : 0<ρ*((b:ℝ)-a) := mul_pos hρ (sub_pos.mpr (by exact_mod_cast hab))
  apply (le_of_mul_le_mul_right _ hden)
  have hh := (div_le_iff₀ (by positivity : 0<2*D)).mp hlen
  calc
    _ ≤ (8*D*E)*((v:ℝ)-u) := by nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤4*E by positivity)]
    _ = _ := by field_simp [hden.ne'] <;> ring

end
end Falconer
