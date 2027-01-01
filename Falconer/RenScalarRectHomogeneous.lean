import Falconer.RenScalarHomogeneousGrowth

namespace Falconer
noncomputable section
open Set Finset
open scoped BigOperators
open Classical
set_option maxHeartbeats 1000000

def renScalarRectValue (m n : ℕ) (f : Fin m → Fin n → ℝ) : ℝ :=
  ∑ i, ∏ j, f i j

def renScalarRect (B : Finset ℝ) (m n : ℕ) (x : ℝ) : Prop :=
  ∃ f g : Fin m → Fin n → ℝ,
    (∀ i j, f i j ∈ B ∧ g i j ∈ B) ∧ x = renScalarRectValue m n f - renScalarRectValue m n g

theorem renScalarRectValue_append (m l n : ℕ) (f : Fin m → Fin n → ℝ)
    (g : Fin l → Fin n → ℝ) :
    renScalarRectValue (m+l) n (Fin.addCases f g) =
      renScalarRectValue m n f + renScalarRectValue l n g := by
  unfold renScalarRectValue
  rw [Fin.sum_univ_add]
  simp

theorem renScalarRectValue_mul (m n p q : ℕ)
    (f : Fin m → Fin n → ℝ) (g : Fin p → Fin q → ℝ) :
    let H := fun i : Fin (m*p) =>
      Fin.addCases (f (finProdFinEquiv.symm i).1) (g (finProdFinEquiv.symm i).2)
    renScalarRectValue (m*p) (n+q) H =
      renScalarRectValue m n f * renScalarRectValue p q g := by
  dsimp only
  unfold renScalarRectValue
  rw [Finset.sum_mul_sum]
  rw [←Fintype.sum_prod_type (fun z : Fin m × Fin p => (∏ j, f z.1 j)*(∏ j,g z.2 j))]
  apply Fintype.sum_equiv finProdFinEquiv.symm
  intro i
  rw [Fin.prod_univ_add]
  simp

theorem renScalarRectValue_pad_cols (m n l : ℕ) (f : Fin m → Fin n → ℝ) :
    renScalarRectValue m (n+l) (fun i=>Fin.addCases (f i) (fun _=>1)) =
      renScalarRectValue m n f := by
  unfold renScalarRectValue
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.prod_univ_add]
  simp

theorem renScalarRectValue_zero (m n : ℕ) (hn : 0 < n) :
    renScalarRectValue m n (fun _ _=>0)=0 := by
  unfold renScalarRectValue
  simp [Nat.ne_of_gt hn]

theorem renScalarRect_pad (B : Finset ℝ) (hzero : 0∈B) (hone : 1∈B)
    {m n m' n' : ℕ} (hm : m≤m') (hn : n≤n') (hn' : 0 < n')
    {x : ℝ} (hx : renScalarRect B m n x) : renScalarRect B m' n' x := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨f,g,hfg,hx⟩ := hx
  let F : Fin m → Fin (n+b) → ℝ := fun i => Fin.addCases (f i) (fun _ : Fin b=>1)
  let G : Fin m → Fin (n+b) → ℝ := fun i => Fin.addCases (g i) (fun _ : Fin b=>1)
  refine ⟨Fin.addCases F (fun _ : Fin a=>fun _=>0),Fin.addCases G (fun _ : Fin a=>fun _=>0),?_,?_⟩
  · intro i j
    refine Fin.addCases (motive:=fun t => Fin.addCases F (fun _ : Fin a=>fun _=>0) t j∈B ∧
      Fin.addCases G (fun _ : Fin a=>fun _=>0) t j∈B) ?_ ?_ i
    · intro k
      simp only [Fin.addCases_left,F,G]
      refine Fin.addCases (motive:=fun t => Fin.addCases (f k) (fun _ : Fin b=>1) t∈B ∧
        Fin.addCases (g k) (fun _ : Fin b=>1) t∈B) ?_ ?_ j
      · intro l
        simpa only [Fin.addCases_left] using hfg k l
      · intro l
        simpa only [Fin.addCases_right] using And.intro hone hone
    · intro k
      simpa only [Fin.addCases_right] using And.intro hzero hzero
  · rw [renScalarRectValue_append,renScalarRectValue_append,renScalarRectValue_zero _ _ hn',
      add_zero,add_zero,renScalarRectValue_pad_cols,renScalarRectValue_pad_cols]
    exact hx

theorem renScalarRect_add_sub (B : Finset ℝ) {m n : ℕ} {x y : ℝ}
    (hx : renScalarRect B m n x) (hy : renScalarRect B m n y) :
    renScalarRect B (m+m) n (x+y) ∧ renScalarRect B (m+m) n (x-y) := by
  obtain ⟨f,g,hfg,hx⟩ := hx
  obtain ⟨p,q,hpq,hy⟩ := hy
  have hmem (f g : Fin m → Fin n → ℝ) (hf : ∀ i j,f i j∈B) (hg : ∀ i j,g i j∈B) :
      ∀ i j,Fin.addCases f g i j∈B := by
    intro i j
    refine Fin.addCases (motive:=fun t=>Fin.addCases f g t j∈B) ?_ ?_ i
    · intro l; simpa only [Fin.addCases_left] using hf l j
    · intro l; simpa only [Fin.addCases_right] using hg l j
  refine ⟨⟨Fin.addCases f p,Fin.addCases g q,?_,?_⟩,⟨Fin.addCases f q,Fin.addCases g p,?_,?_⟩⟩
  · exact fun i j=>⟨hmem f p (fun i j=>(hfg i j).1) (fun i j=>(hpq i j).1) i j,
      hmem g q (fun i j=>(hfg i j).2) (fun i j=>(hpq i j).2) i j⟩
  · rw [renScalarRectValue_append,renScalarRectValue_append,hx,hy]; ring
  · exact fun i j=>⟨hmem f q (fun i j=>(hfg i j).1) (fun i j=>(hpq i j).2) i j,
      hmem g p (fun i j=>(hfg i j).2) (fun i j=>(hpq i j).1) i j⟩
  · rw [renScalarRectValue_append,renScalarRectValue_append,hx,hy]; ring

theorem renScalarRect_mul (B : Finset ℝ) {m n : ℕ} {x y : ℝ}
    (hx : renScalarRect B m n x) (hy : renScalarRect B m n y) :
    renScalarRect B (m*m+m*m) (n+n) (x*y) := by
  obtain ⟨f,g,hfg,hx⟩ := hx
  obtain ⟨p,q,hpq,hy⟩ := hy
  let H : (Fin m → Fin n → ℝ) → (Fin m → Fin n → ℝ) → Fin (m*m) → Fin (n+n) → ℝ := fun a b i =>
    Fin.addCases (a (finProdFinEquiv.symm i).1) (b (finProdFinEquiv.symm i).2)
  have hmem (a b : Fin m → Fin n → ℝ) (ha : ∀ i j,a i j∈B) (hb : ∀ i j,b i j∈B) :
      ∀ i j,H a b i j∈B := by
    intro i j
    unfold H
    refine Fin.addCases (motive:=fun t=>Fin.addCases (a (finProdFinEquiv.symm i).1)
      (b (finProdFinEquiv.symm i).2) t∈B) ?_ ?_ j
    · intro l; simpa only [Fin.addCases_left] using ha (finProdFinEquiv.symm i).1 l
    · intro l; simpa only [Fin.addCases_right] using hb (finProdFinEquiv.symm i).2 l
  let F : Fin (m*m+m*m) → Fin (n+n) → ℝ := Fin.addCases (H f p) (H g q)
  let G : Fin (m*m+m*m) → Fin (n+n) → ℝ := Fin.addCases (H f q) (H g p)
  refine ⟨F,G,?_,?_⟩
  · intro i j
    refine Fin.addCases (motive:=fun t=>F t j∈B ∧ G t j∈B) ?_ ?_ i
    · intro l
      simpa only [F,G,Fin.addCases_left,Fin.addCases_right] using And.intro (hmem f p (fun i j=>(hfg i j).1) (fun i j=>(hpq i j).1) l j)
        (hmem f q (fun i j=>(hfg i j).1) (fun i j=>(hpq i j).2) l j)
    · intro l
      simpa only [F,G,Fin.addCases_left,Fin.addCases_right] using And.intro (hmem g q (fun i j=>(hfg i j).2) (fun i j=>(hpq i j).2) l j)
        (hmem g p (fun i j=>(hfg i j).2) (fun i j=>(hpq i j).1) l j)
  · unfold F G
    rw [renScalarRectValue_append,renScalarRectValue_append]
    simp only [H,renScalarRectValue_mul]
    rw [hx,hy]
    ring

def renScalarRectSize : ℕ → ℕ
  | 0 => 1
  | j+1 => 2*(renScalarRectSize j)^2

theorem renScalarRectSize_pos (j : ℕ) : 0 < renScalarRectSize j := by
  induction j with
  | zero => decide
  | succ j ih => rw [renScalarRectSize]; positivity

theorem renScalarRect_generated (B : Finset ℝ) (hzero : 0∈B) (hone : 1∈B)
    (j : ℕ) : ∀ x∈renScalarGenerated (B : Set ℝ) j,
      renScalarRect B (renScalarRectSize j) (renScalarRectSize j) x := by
  induction j with
  | zero =>
    intro x hx
    refine ⟨fun _ _=>x,fun _ _=>0,fun _ _=>⟨hx,hzero⟩,?_⟩
    simp [renScalarRectSize,renScalarRectValue]
  | succ j ih =>
    let s:=renScalarRectSize j
    have hs : 0<s := renScalarRectSize_pos j
    let t:=renScalarRectSize (j+1)
    have ht : 0<t := renScalarRectSize_pos (j+1)
    have hst : s+s≤t := by
      change s+s≤2*s^2
      nlinarith [Nat.one_le_iff_ne_zero.mpr hs.ne']
    have he : s*s+s*s=t := by change _=2*s^2; ring
    intro x hx
    rcases hx with hx|⟨a,ha,b,hb,h⟩
    · exact renScalarRect_pad B hzero hone (by omega : s≤t) (by omega : s≤t) ht (ih x hx)
    · have Ha := ih a ha
      have Hb := ih b hb
      rcases h with rfl|rfl|rfl
      · exact renScalarRect_pad B hzero hone hst (by omega : s≤t) ht (renScalarRect_add_sub B Ha Hb).1
      · exact renScalarRect_pad B hzero hone hst (by omega : s≤t) ht (renScalarRect_add_sub B Ha Hb).2
      · exact renScalarRect_pad B hzero hone he.le hst ht (renScalarRect_mul B Ha Hb)

theorem renScalarGenerated_homogeneous (B : Finset ℝ) (hzero : 0∈B) (hone : 1∈B)
    (j : ℕ) (x : ℝ) (hx : x∈renScalarGenerated (B : Set ℝ) j) :
    ∃ f g : Fin (renScalarRectSize j) → Fin (renScalarRectSize j) → ℝ,
      (∀ i j,f i j∈B ∧ g i j∈B) ∧ x=renHomogeneousScalar (renScalarRectSize j) f g :=
  renScalarRect_generated B hzero hone j x hx

end
end Falconer
