import Falconer.IntegratedGraph
import Falconer.ActiveIncidence
import Falconer.ActualRetainedGeometry

/-! Whole-label routing for §4 (C). The order is null, radial, first
angular, second angular, retained. The decisions are on the fixed centers
and incidence masses, not on the integration variables. -/

open MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Falconer

inductive GraphRoute
  | nullIncidence | radial | angular₁ | angular₂ | retained
  deriving DecidableEq

noncomputable def graphRoute (active : Prop) (τ r a b : ℝ) : GraphRoute := by
  classical
  exact if ¬active then .nullIncidence else if τ < r then .radial else
    if τ < a then .angular₁ else if τ < b then .angular₂ else .retained

theorem graphRoute_null_iff (active : Prop) (τ r a b : ℝ) :
    graphRoute active τ r a b = .nullIncidence ↔ ¬active := by
  classical
  unfold graphRoute
  split_ifs <;> simp_all

theorem graphRoute_radial_iff (active : Prop) (τ r a b : ℝ) :
    graphRoute active τ r a b = .radial ↔ active ∧ τ < r := by
  classical
  unfold graphRoute
  split_ifs <;> simp_all

theorem graphRoute_angular₁_iff (active : Prop) (τ r a b : ℝ) :
    graphRoute active τ r a b = .angular₁ ↔ active ∧ r ≤ τ ∧ τ < a := by
  classical
  unfold graphRoute
  split_ifs <;> simp_all [not_lt]

theorem graphRoute_angular₂_iff (active : Prop) (τ r a b : ℝ) :
    graphRoute active τ r a b = .angular₂ ↔ active ∧ r ≤ τ ∧ a ≤ τ ∧ τ < b := by
  classical
  unfold graphRoute
  split_ifs <;> simp_all [not_lt]

theorem graphRoute_retained_iff (active : Prop) (τ r a b : ℝ) :
    graphRoute active τ r a b = .retained ↔ active ∧ r ≤ τ ∧ a ≤ τ ∧ b ≤ τ := by
  classical
  unfold graphRoute
  split_ifs <;> simp_all [not_lt]

/-- Row/column and cap-pair label routing using the actual same tests as
the Schur-bound retained relation. Equality at every threshold is retained. -/
noncomputable def retainedEdgeRoute {A D E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (active₁ : A → Prop) (active₂ : D → Prop)
    (φ₁ : A → ℝ) (φ₂ : D → ℝ) (B₁ : A → E) (B₂ : D → F)
    (τ : ℝ) (u v : A × D) : GraphRoute :=
  graphRoute (active₁ u.1 ∧ active₂ u.2 ∧ active₁ v.1 ∧ active₂ v.2)
    τ |(φ₁ u.1 - φ₁ v.1) + (φ₂ u.2 - φ₂ v.2)|
    ‖B₁ u.1 - B₁ v.1‖ ‖B₂ u.2 - B₂ v.2‖

theorem retainedEdgeRoute_retained_iff {A D E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (active₁ : A → Prop) (active₂ : D → Prop)
    (φ₁ : A → ℝ) (φ₂ : D → ℝ) (B₁ : A → E) (B₂ : D → F)
    (τ : ℝ) (u v : A × D) :
    retainedEdgeRoute active₁ active₂ φ₁ φ₂ B₁ B₂ τ u v = .retained ↔
      RetainedAdj active₁ active₂ φ₁ φ₂ B₁ B₂ τ u v := by
  unfold retainedEdgeRoute RetainedAdj
  rw [graphRoute_retained_iff]
  tauto

/-- Explicit physical scalar-angular pair at the two fixed cap centers.
Here the zoom phase is supplied, and physical scaling is the same for
every cell within the graph. No independent angular map is inserted. -/
noncomputable def actualRetainedEdgeRoute {A D : Type*} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (ω₁ ω₂ : E)
    (point₁ : A → E) (point₂ : D → E)
    (active₁ : A → Prop) (active₂ : D → Prop) (τ : ℝ)
    (u v : A × D) : GraphRoute :=
  retainedEdgeRoute (E := E) (F := E) active₁ active₂
    (fun z => a * Ψ (a,(ω₁,point₁ z)))
    (fun z => a * Ψ (a,(ω₂,point₂ z)))
    (fun z => a • retainedAngular Ψ (a,(ω₁,point₁ z)))
    (fun z => a • retainedAngular Ψ (a,(ω₂,point₂ z))) τ u v


theorem actualRetainedEdgeRoute_retained_iff {A D : Type*} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (ω₁ ω₂ : E)
    (point₁ : A → E) (point₂ : D → E)
    (active₁ : A → Prop) (active₂ : D → Prop) (τ : ℝ)
    (u v : A × D) :
    actualRetainedEdgeRoute Ψ a ω₁ ω₂ point₁ point₂ active₁ active₂ τ u v = .retained ↔
      RetainedAdj (E := E) (F := E) active₁ active₂
        (fun z => a * Ψ (a,(ω₁,point₁ z)))
        (fun z => a * Ψ (a,(ω₂,point₂ z)))
        (fun z => a • retainedAngular Ψ (a,(ω₁,point₁ z)))
        (fun z => a • retainedAngular Ψ (a,(ω₂,point₂ z))) τ u v := by
  unfold actualRetainedEdgeRoute
  exact retainedEdgeRoute_retained_iff _ _ _ _ _ _ _ _ _

/-- The actual retained route has the same row-column symmetry as
condition (C); rejection priority does not change that relation. -/
theorem actualRetainedEdgeRoute_retained_symm {A D : Type*} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (Ψ : ℝ × (E × E) → ℝ) (a : ℝ) (ω₁ ω₂ : E)
    (point₁ : A → E) (point₂ : D → E)
    (active₁ : A → Prop) (active₂ : D → Prop) (τ : ℝ) :
    Symmetric (fun u v =>
      actualRetainedEdgeRoute Ψ a ω₁ ω₂ point₁ point₂ active₁ active₂ τ u v = .retained) := by
  intro u v h
  rw [actualRetainedEdgeRoute_retained_iff] at h ⊢
  exact retainedAdj_symm _ _ _ _ _ _ _ h

/-- Two distinct routes yield disjoint filtered label sets. -/
theorem graphRoute_filter_disjoint {L : Type*} (s : Finset L)
    (route : L → GraphRoute) (k l : GraphRoute) (h : k ≠ l) :
    Disjoint (s.filter fun i => route i = k) (s.filter fun i => route i = l) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact h ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

/-- All labels are counted exactly once, independently of edge values. -/
theorem graphRoute_sum {L G : Type*} [AddCommMonoid G] (s : Finset L)
    (route : L → GraphRoute) (f : L → G) :
    ∑ i ∈ s, f i =
      (∑ i ∈ s.filter (fun i => route i = .nullIncidence), f i) +
      (∑ i ∈ s.filter (fun i => route i = .radial), f i) +
      (∑ i ∈ s.filter (fun i => route i = .angular₁), f i) +
      (∑ i ∈ s.filter (fun i => route i = .angular₂), f i) +
      (∑ i ∈ s.filter (fun i => route i = .retained), f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    cases h : route i <;> simp [Finset.filter_insert, hi, h, ih, add_comm, add_left_comm, add_assoc]

/-- Integrate first, then route each entire label. Inactive terms vanish
exactly; rejection branches are not indicator functions on the sphere. -/
theorem graphRoute_integral_sum {L Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (s : Finset L) (route : L → GraphRoute)
    (F : L → Z → ℂ) (hF : ∀ i ∈ s, Integrable (F i) μ)
    (hnull : ∀ i ∈ s, route i = .nullIncidence → F i =ᵐ[μ] 0) :
    (∫ z, ∑ i ∈ s, F i z ∂μ) =
      (∑ i ∈ s.filter (fun i => route i = .radial), ∫ z, F i z ∂μ) +
      (∑ i ∈ s.filter (fun i => route i = .angular₁), ∫ z, F i z ∂μ) +
      (∑ i ∈ s.filter (fun i => route i = .angular₂), ∫ z, F i z ∂μ) +
      (∑ i ∈ s.filter (fun i => route i = .retained), ∫ z, F i z ∂μ) := by
  rw [integral_finset_sum s hF, graphRoute_sum s route]
  have hn : (∑ i ∈ s.filter (fun i => route i = .nullIncidence), ∫ z, F i z ∂μ) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [integral_congr_ae (hnull i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)]
    simp
  rw [hn, zero_add]

/-- In particular a null weighted incidence at either row or column
factor kills the whole integrated label, regardless of the other factor.
The weight may include both angular cap cutoffs. -/
theorem nullIncidence_integral_mul_zero {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Measure X) [SFinite ν]
    (w : A → ℝ) (b K : A → X → ℂ)
    (hw : ∀ a, 0 ≤ w a)
    (hi : Integrable (fun z : A × X => w z.1 * ‖b z.1 z.2‖^2) (μ.prod ν))
    (hz : incidenceMass (μ := μ) (ν := ν) w b = 0)
    (G : A → ℂ) :
    (∫ a, (w a : ℂ) * (∫ x, K a x * b a x ∂ν) * G a ∂μ) = 0 := by
  have h := ae_weight_mul_transform_zero_of_incidenceMass_zero w b hw hi hz K
  have he : (fun a => (w a : ℂ) * (∫ x, K a x * b a x ∂ν) * G a) =ᵐ[μ]
      (0 : A → ℂ) := by
    filter_upwards [h] with a ha
    simp [ha]
  rw [integral_congr_ae he]
  simp

/-- All four actual child incidences use the same entire cap-pair weight.
The two column transforms are conjugated in the edge. A null incidence
in any of the four positions makes the entire weighted integrand zero
almost everywhere, even for a complex multiplier on the shell. -/
theorem fourGraphEdge_ae_zero_of_null
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Fin 4 → Measure X) [∀ i, SFinite (ν i)]
    (w : A → ℝ) (b K : Fin 4 → A → X → ℂ)
    (hw : ∀ a, 0 ≤ w a)
    (hi : ∀ i : Fin 4, Integrable
      (fun z : A × X => w z.1 * ‖b i z.1 z.2‖^2) (μ.prod (ν i)))
    (hz : ∃ i : Fin 4, incidenceMass (μ := μ) (ν := ν i) w (b i) = 0)
    (G : A → ℂ) :
    let T := fun (i : Fin 4) (a : A) => ∫ x, K i a x * b i a x ∂(ν i)
    (fun a => (w a : ℂ) * ((T 0 a * T 1 a) *
      conj (T 2 a * T 3 a)) * G a) =ᵐ[μ] 0 := by
  dsimp only
  obtain ⟨i,hi0⟩ := hz
  have H := ae_weight_mul_transform_zero_of_incidenceMass_zero w (b i) hw (hi i) hi0 (K i)
  filter_upwards [H] with a h
  by_cases hw0 : (w a : ℂ) = 0
  · simp [hw0]
  · have ht := (mul_eq_zero.mp h).resolve_left hw0
    fin_cases i
    · have h0 : (∫ x, K 0 a x * b 0 a x ∂(ν 0)) = 0 := ht
      simp [h0]
    · have h0 : (∫ x, K 1 a x * b 1 a x ∂(ν 1)) = 0 := ht
      simp [h0]
    · have h0 : (∫ x, K 2 a x * b 2 a x ∂(ν 2)) = 0 := ht
      simp [h0]
    · have h0 : (∫ x, K 3 a x * b 3 a x ∂(ν 3)) = 0 := ht
      simp [h0]

/-- Therefore a null incidence label contributes exactly zero to the
integrated graph with the actual four row/column transforms. -/
theorem fourGraphEdge_integral_zero_of_null
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Fin 4 → Measure X) [∀ i, SFinite (ν i)]
    (w : A → ℝ) (b K : Fin 4 → A → X → ℂ)
    (hw : ∀ a, 0 ≤ w a)
    (hi : ∀ i : Fin 4, Integrable
      (fun z : A × X => w z.1 * ‖b i z.1 z.2‖^2) (μ.prod (ν i)))
    (hz : ∃ i : Fin 4, incidenceMass (μ := μ) (ν := ν i) w (b i) = 0)
    (G : A → ℂ) :
    let T := fun (i : Fin 4) (a : A) => ∫ x, K i a x * b i a x ∂(ν i)
    (∫ a, (w a : ℂ) * ((T 0 a * T 1 a) *
      conj (T 2 a * T 3 a)) * G a ∂μ) = 0 := by
  dsimp only
  rw [integral_congr_ae (fourGraphEdge_ae_zero_of_null μ ν w b K hw hi hz G)]
  simp

/-- Nonpositive weighted incidence is exactly null, since the squared
symbol and whole cap-pair weight are nonnegative. The null route therefore
requires no assumed witness or cancellation. -/
theorem graphRoute_null_of_weighted_incidence
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Fin 4 → Measure X)
    (w : A → ℝ) (b : Fin 4 → A → X → ℂ)
    (hw : ∀ a, 0 ≤ w a) (τ r a₁ a₂ : ℝ) :
    graphRoute (∀ i : Fin 4, 0 < incidenceMass (μ := μ) (ν := ν i) w (b i))
      τ r a₁ a₂ = .nullIncidence ↔
    (∃ i : Fin 4, incidenceMass (μ := μ) (ν := ν i) w (b i) = 0) := by
  rw [graphRoute_null_iff]
  have hpos (i : Fin 4) : 0 ≤ incidenceMass (μ := μ) (ν := ν i) w (b i) :=
    integral_nonneg (fun z => mul_nonneg (hw z.1) (sq_nonneg _))
  constructor
  · intro hn
    push_neg at hn
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,le_antisymm hi (hpos i)⟩
  · rintro ⟨i,hi⟩ h
    exact (ne_of_gt (h i)) hi

/-- Whole actual cap-pair edge integrands: the routing is performed
after integration, with the null branch discharged from the four
nonnegative incidence masses. No smoothness of any label test is used. -/
theorem weightedGraphRoute_integral_sum
    {L A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (s : Finset L) (μ : Measure A)
    (ν : L → Fin 4 → Measure X) [∀ l i, SFinite (ν l i)]
    (w : L → A → ℝ) (b K : L → Fin 4 → A → X → ℂ)
    (G : L → A → ℂ) (τ : ℝ) (r a₁ a₂ : L → ℝ)
    (hw : ∀ l ∈ s, ∀ a, 0 ≤ w l a)
    (hi : ∀ l ∈ s, ∀ i : Fin 4, Integrable
      (fun z : A × X => w l z.1 * ‖b l i z.1 z.2‖^2) (μ.prod (ν l i)))
    (F : L → A → ℂ)
    (hF : ∀ l ∈ s, Integrable (F l) μ)
    (heq : ∀ l ∈ s, F l =
      let T := fun (i : Fin 4) (a : A) => ∫ x, K l i a x * b l i a x ∂(ν l i)
      fun a => (w l a : ℂ) * ((T 0 a * T 1 a) * conj (T 2 a * T 3 a)) * G l a) :
    let route := fun l => graphRoute
      (∀ i : Fin 4, 0 < incidenceMass (μ := μ) (ν := ν l i) (w l) (b l i))
      τ (r l) (a₁ l) (a₂ l)
    (∫ z, ∑ l ∈ s, F l z ∂μ) =
      (∑ l ∈ s.filter (fun l => route l = .radial), ∫ z, F l z ∂μ) +
      (∑ l ∈ s.filter (fun l => route l = .angular₁), ∫ z, F l z ∂μ) +
      (∑ l ∈ s.filter (fun l => route l = .angular₂), ∫ z, F l z ∂μ) +
      (∑ l ∈ s.filter (fun l => route l = .retained), ∫ z, F l z ∂μ) := by
  dsimp only
  apply graphRoute_integral_sum μ s _ F hF
  intro l hl hn
  rw [heq l hl]
  have hz := (graphRoute_null_of_weighted_incidence μ (ν l) (w l) (b l)
    (hw l hl) τ (r l) (a₁ l) (a₂ l)).mp hn
  exact fourGraphEdge_ae_zero_of_null μ (ν l) (w l) (b l) (K l)
    (hw l hl) (hi l hl) hz (G l)

/-- Route-specific error assembly for the existing Schur graph energy
estimate. The retained part pays only its uniform graph degree; the
three rejected routes may have separate label-dependent bounds.
Inactive labels have cost zero. -/
theorem graphRoute_energy_bound
    {Z ι κ : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (s : Finset ι) (caps : Finset κ)
    (route : κ → ι → ι → GraphRoute)
    (R : ℕ) (hsym : ∀ c, Symmetric (fun i j => route c i j = .retained))
    (hR : ∀ c ∈ caps, ∀ i ∈ s,
      (s.filter (fun j => route c i j = .retained)).card ≤ R)
    (F : ι → Z → ℂ) (w : κ → Z → ℝ)
    (hw : ∀ x c, c ∈ caps → 0 ≤ w c x)
    (hpart : ∀ x, ∑ c ∈ caps, w c x = 1)
    (hchild : ∀ i ∈ s, Integrable (fun x => ‖F i x‖^2) μ)
    (hedge : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s,
      Integrable (fun x => (w c x : ℂ) * (F i x * conj (F j x))) μ)
    (er e₁ e₂ : κ → ι → ι → ℝ)
    (hn : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s, route c i j = .nullIncidence →
      (∫ x, (w c x : ℂ) * (F i x * conj (F j x)) ∂μ) = 0)
    (hr : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s, route c i j = .radial →
      ‖∫ x, (w c x : ℂ) * (F i x * conj (F j x)) ∂μ‖ ≤ er c i j)
    (h₁ : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s, route c i j = .angular₁ →
      ‖∫ x, (w c x : ℂ) * (F i x * conj (F j x)) ∂μ‖ ≤ e₁ c i j)
    (h₂ : ∀ c ∈ caps, ∀ i ∈ s, ∀ j ∈ s, route c i j = .angular₂ →
      ‖∫ x, (w c x : ℂ) * (F i x * conj (F j x)) ∂μ‖ ≤ e₂ c i j) :
    let err := fun c i j => match route c i j with
      | .radial => er c i j
      | .angular₁ => e₁ c i j
      | .angular₂ => e₂ c i j
      | _ => 0
    (∫ x, ‖∑ i ∈ s, F i x‖^2 ∂μ) ≤
      (R : ℝ) * (∑ i ∈ s, ∫ x, ‖F i x‖^2 ∂μ) +
      ∑ c ∈ caps, ∑ i ∈ s,
        ∑ j ∈ s.filter (fun j => route c i j ≠ .retained), err c i j := by
  dsimp only
  apply integrated_graph_energy_le μ s caps
    (fun c i j => route c i j = .retained) hsym R hR F w hw hpart hchild hedge
  intro c hc i hi j hj
  obtain ⟨hjs,hjr⟩ := Finset.mem_filter.mp hj
  cases h : route c i j
  · simpa [h, hn c hc i hi j hjs h]
  · simpa [h] using hr c hc i hi j hjs h
  · simpa [h] using h₁ c hc i hi j hjs h
  · simpa [h] using h₂ c hc i hi j hjs h
  · exact (hjr h).elim

/-- A null cap-cell mass in its original angular measure stays null
after adjoining the other angle and radial variable. The phase kernel
may depend arbitrarily on these additional variables; the zero-symbol
set is furnished independently of them by the incidence mass. -/
theorem nullIncidence_ae_product_parameter_zero
    {A T X : Type*} [MeasurableSpace A] [MeasurableSpace T]
    [MeasurableSpace X] (μ : Measure A) (ρ : Measure T) (ν : Measure X)
    [SFinite ν]
    (w : A → ℝ) (b : A → X → ℂ) (K : A × T → X → ℂ)
    (hw : ∀ a, 0 ≤ w a)
    (hi : Integrable (fun z : A × X => w z.1 * ‖b z.1 z.2‖^2) (μ.prod ν))
    (hz : incidenceMass (μ := μ) (ν := ν) w b = 0) :
    ∀ᵐ p ∂μ.prod ρ, (w p.1 : ℂ) * (∫ x, K p x * b p.1 x ∂ν) = 0 := by
  have h := ae_ae_symbol_zero_of_incidenceMass_zero w b hw hi hz
  have h' : ∀ᵐ p ∂μ.prod ρ, 0 < w p.1 → ∀ᵐ x ∂ν, b p.1 x = 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ρ)).tendsto_ae.eventually h
  filter_upwards [h'] with p hp
  rcases eq_or_lt_of_le (hw p.1) with h0 | h0
  · simp [← h0]
  · have he : (fun x => K p x * b p.1 x) =ᵐ[ν] (0 : X → ℂ) := by
      filter_upwards [hp h0] with x hx
      simp [hx]
    rw [integral_congr_ae he]
    simp

example : graphRoute True 1 1 1 1 = .retained := by simp [graphRoute]
example : graphRoute True 1 2 2 2 = .radial := by norm_num [graphRoute]
example : graphRoute True 1 1 2 2 = .angular₁ := by norm_num [graphRoute]
example : graphRoute False 1 2 2 2 = .nullIncidence := by simp [graphRoute]

end Falconer
