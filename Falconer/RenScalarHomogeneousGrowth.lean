import Falconer.RenScalarWeightedUnit
import Falconer.RenSliceGrowthHook

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

/-- One nonempty homogeneous addition/product expression of fixed arity.
The two sums have exactly s terms of degree s each. -/
def renHomogeneousScalar (s : ℕ) (f g : Fin s → Fin s → ℝ) : ℝ :=
  (∑ i, ∏ j, f i j) - (∑ i, ∏ j, g i j)

/-- This is the explicit remaining scalar Bourgain–Gamburd Proposition 4
interface, stated for weighted finite laws with both normalized endpoints.
Without `0,1∈B` the uniform unit-target conclusion is false; actual
`renSliceScalar_unit_localized` supplies both original endpoints. The
optional approximation
power p is the stronger precision form following that proposition.
No theorem of this module asserts this deep input. -/
def renRealIntervalGrowth (α p : ℝ) : Prop :=
  ∃ s : ℕ, 0<s ∧ ∃ σ₀>0,
    ∀ (B : Finset ℝ) (w : ℝ → ℝ) (σ : ℝ),
      0<σ → σ≤σ₀ → σ≤1 →
      0∈B → 1∈B → (∀ y∈B,0≤y ∧ y≤1) → (∀ y∈B,0≤w y) →
      (∑ y∈B,w y)=1 →
      (∀ c ρ, σ≤ρ → ρ≤1 → renSliceScalarMass B w c ρ≤2*(2*ρ)^α) →
      ∀ t : ℝ, 0≤t → t≤1 →
        ∃ f g : Fin s → Fin s → ℝ,
          (∀ i j, f i j∈B ∧ g i j∈B) ∧
          |t-renHomogeneousScalar s f g|≤σ^p

theorem renScalarGenerated_mono_stage (S : Set ℝ) {i j : ℕ} (h : i≤j) :
    renScalarGenerated S i ⊆ renScalarGenerated S j := by
  induction h with
  | refl => exact subset_rfl
  | step h ih => exact ih.trans (renSliceGenerated_step S _)

theorem renScalarGenerated_stage_prod (S : Set ℝ) (n j : ℕ)
    (f : Fin (n+1) → ℝ) (hf : ∀ i, f i∈renScalarGenerated S j) :
    (∏ i, f i) ∈ renScalarGenerated S (j+n) := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
      rw [Fin.prod_univ_succ]
      exact Or.inr ⟨f 0,renScalarGenerated_mono_stage S (Nat.le_add_right j n) (hf 0),
        ∏ i : Fin (n+1), f i.succ,ih (fun i => f i.succ) (fun i => hf i.succ),
        Or.inr (Or.inr rfl)⟩

theorem renScalarGenerated_stage_sum (S : Set ℝ) (n j : ℕ)
    (f : Fin (n+1) → ℝ) (hf : ∀ i, f i∈renScalarGenerated S j) :
    (∑ i, f i) ∈ renScalarGenerated S (j+n) := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      exact Or.inr ⟨f 0,renScalarGenerated_mono_stage S (Nat.le_add_right j n) (hf 0),
        ∑ i : Fin (n+1), f i.succ,ih (fun i => f i.succ) (fun i => hf i.succ),Or.inl rfl⟩

/-- Homogeneity cancels the affine denominator of every scalar
generator simultaneously, with no division closure assumed for S. -/
theorem renScalarGenerated_clear_homogeneous (A B : Finset ℝ)
    (hB : B⊆A) {u D : ℝ} (hu : u∈A) (hD : 0<D)
    (s : ℕ) (hs : 0<s) (f g : Fin s → Fin s → ℝ)
    (hfg : ∀ i j, f i j∈B.image (fun x => (x-u)/D) ∧
      g i j∈B.image (fun x => (x-u)/D)) :
    D^s*renHomogeneousScalar s f g ∈ renScalarGenerated (↑A : Set ℝ) (2*s) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  let S : Set ℝ := ↑A
  have hterm (x : ℝ) (hx : x∈B.image (fun x => (x-u)/D)) :
      D*x ∈ renScalarGenerated S 1 := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have he : D*((y-u)/D)=y-u := by field_simp [hD.ne']
    rw [he]
    exact Or.inr ⟨y,hB hy,u,hu,Or.inr (Or.inl rfl)⟩
  have hsum (h : Fin (n+1)→Fin (n+1)→ℝ)
      (hh : ∀ i j, h i j∈B.image (fun x => (x-u)/D)) :
      (∑ i, ∏ j, D*h i j) ∈ renScalarGenerated S ((1+n)+n) := by
    exact renScalarGenerated_stage_sum S n (1+n) _ (fun i =>
      renScalarGenerated_stage_prod S n 1 _ (fun j => hterm _ (hh i j)))
  have he (h : Fin (n+1)→Fin (n+1)→ℝ) :
      D^(n+1)*(∑ i, ∏ j, h i j)=∑ i, ∏ j, D*h i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_mul_distrib]
    simp
  rw [renHomogeneousScalar,mul_sub,he f,he g]
  have hstage : (1+n)+n+1=2*(n+1) := by omega
  rw [←hstage]
  exact Or.inr ⟨_,hsum f (fun i j => (hfg i j).1),_,
    hsum g (fun i j => (hfg i j).2),Or.inr (Or.inl rfl)⟩

/-- Exact undoing of the normalized unit interval, including negative
target scalars by exchanging the two sums. Error is D^s times the
unit-interval approximation error. -/
theorem renScalarGenerated_scaled_interval (A B : Finset ℝ)
    (hB : B⊆A) {u D σ p : ℝ} (hu : u∈A) (hD : 0<D) (hσ : 0<σ)
    (s : ℕ) (hs : 0<s)
    (hDense : ∀ t : ℝ, 0≤t → t≤1 →
      ∃ f g : Fin s → Fin s → ℝ,
        (∀ i j, f i j∈B.image (fun x => (x-u)/D) ∧
          g i j∈B.image (fun x => (x-u)/D)) ∧
        |t-renHomogeneousScalar s f g|≤σ^p) :
    ∀ v : ℝ, |v|≤D^s → ∃ a ∈ renScalarGenerated (↑A : Set ℝ) (2*s),
      |v-a|≤D^s*σ^p := by
  intro v hv
  have hDs : 0<D^s := by positivity
  let t := |v|/D^s
  obtain ⟨f,g,hfg,herr⟩ := hDense t (div_nonneg (abs_nonneg _) hDs.le)
    ((div_le_one hDs).mpr hv)
  have he : abs (|v| - D^s*renHomogeneousScalar s f g) ≤ D^s*σ^p := by
    have hE : D^s*(t-renHomogeneousScalar s f g)=|v|-D^s*renHomogeneousScalar s f g := by
      dsimp [t]; field_simp [hDs.ne'] <;> ring
    rw [← hE,abs_mul,abs_of_pos hDs]
    exact mul_le_mul_of_nonneg_left herr hDs.le
  by_cases h : 0≤v
  · refine ⟨D^s*renHomogeneousScalar s f g,
      renScalarGenerated_clear_homogeneous A B hB hu hD s hs f g hfg,?_⟩
    simpa [abs_of_nonneg h] using he
  · refine ⟨D^s*renHomogeneousScalar s g f,
      renScalarGenerated_clear_homogeneous A B hB hu hD s hs g f
        (fun i j => ⟨(hfg i j).2,(hfg i j).1⟩),?_⟩
    have hh : renHomogeneousScalar s g f= -renHomogeneousScalar s f g := by unfold renHomogeneousScalar; ring
    rw [hh]
    rw [abs_of_neg (lt_of_not_ge h)] at he
    rw [show v-D^s*(-renHomogeneousScalar s f g) =
      -(-v-D^s*renHomogeneousScalar s f g) by ring,abs_neg]
    exact he

end
end Falconer
