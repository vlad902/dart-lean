module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice

@[expose] public section

/-! # Normal form for coproducts of algebras over `k^ι` (Bergman's Prop. 4.1)

G. M. Bergman, *Modules over coproducts of rings*, Trans. Amer. Math. Soc. **200** (1974) 1–32,
§4 and §9.  Let `R₀ = k^ι` (orthogonal idempotents `εᵢ`) and let `A l` (`l : Λ`) be `R₀`-algebras
with *homogeneous* bases `{εᵢ} ∪ {x : fac x = l}`, each letter `x` with a left index `src x` and a
right index `tgt x` (`x = ε_{src x} x ε_{tgt x}`).  A *monomial* is a pair `(w, i)` with `w` a
word of letters whose consecutive letters come from different factors and match indices
(`tgt xⱼ = src xⱼ₊₁`), ending at `i` (`tgt` of the last letter, or any `i` for the empty word);
it stands for `x₁ ⋯ xₙ · εᵢ`.

* `Alph.Mono` — the monomials;
* `NF.rho` — Bergman's module `N = k^{(monomials)}` with its `A l`-module structures
  (`ρ_l a (w) = Ψ_{strip w} (a · h_w)`, `h_w` the first letter if it is an `l`-letter, else
  `ε_{start w}`).  All module axioms come from the basis expansion in `A l`;
* `NF.basisOfRep` — a ring `S` that receives compatible algebra maps `β l : A l → S`, is generated
  by their images, and acts on `N` compatibly (`γ ∘ β l = ρ l`), has the monomials as a `k`-basis.
-/

namespace DartLean

namespace CoprodWords

/-- The letter data: each letter has a factor and left/right indices. -/
structure Alph (ι Λ X : Type*) where
  /-- The factor a letter comes from. -/
  fac : X → Λ
  /-- Left index: `x = ε_{src x} * x`. -/
  src : X → ι
  /-- Right index: `x = x * ε_{tgt x}`. -/
  tgt : X → ι

namespace Alph

variable {ι Λ X : Type*} (α : Alph ι Λ X)

/-- The left index of the monomial `(w, i)`. -/
def start : List X → ι → ι
  | [], i => i
  | x :: _, _ => α.src x

/-- Validity of `(w, i)`: alternating factors, matching indices, ending at `i`. -/
def Valid : List X → ι → Prop
  | [], _ => True
  | x :: w, i => Valid w i ∧ α.tgt x = α.start w i ∧ ∀ y ∈ w.head?, α.fac x ≠ α.fac y

instance decValid [DecidableEq ι] [DecidableEq Λ] :
    ∀ (w : List X) (i : ι), Decidable (α.Valid w i)
  | [], _ => isTrue trivial
  | x :: w, i =>
    haveI := decValid w i
    inferInstanceAs (Decidable (_ ∧ _ ∧ ∀ y ∈ w.head?, α.fac x ≠ α.fac y))

/-- Monomials. -/
abbrev Mono : Type _ := {p : List X × ι // α.Valid p.1 p.2}

/-- The factor of the first letter (`none` for the empty word). -/
def hd (w : List X) : Option Λ := w.head?.map α.fac

@[simp] theorem start_nil (i : ι) : α.start [] i = i := rfl
@[simp] theorem start_cons (x : X) (w : List X) (i : ι) : α.start (x :: w) i = α.src x := rfl
@[simp] theorem valid_nil (i : ι) : α.Valid [] i := trivial
theorem valid_cons {x : X} {w : List X} {i : ι} :
    α.Valid (x :: w) i ↔ α.Valid w i ∧ α.tgt x = α.start w i ∧ α.hd w ≠ some (α.fac x) := by
  simp only [Valid, hd]
  cases w <;> simp [eq_comm]

@[simp] theorem hd_nil : α.hd ([] : List X) = none := rfl
@[simp] theorem hd_cons (x : X) (w : List X) : α.hd (x :: w) = some (α.fac x) := rfl

theorem valid_of_cons {x : X} {w : List X} {i : ι} (h : α.Valid (x :: w) i) : α.Valid w i :=
  ((α.valid_cons).1 h).1

/-- The monomial `x :: u`. -/
def Mono.cons {α : Alph ι Λ X} (x : X) (u : α.Mono) (h1 : α.tgt x = α.start u.val.1 u.val.2)
    (h2 : α.hd u.val.1 ≠ some (α.fac x)) : α.Mono :=
  ⟨(x :: u.val.1, u.val.2), (α.valid_cons).2 ⟨u.property, h1, h2⟩⟩

/-- The tail of a monomial. -/
def Mono.tail {α : Alph ι Λ X} (u : α.Mono) : α.Mono :=
  ⟨(u.val.1.tail, u.val.2), by
    obtain ⟨⟨w, i⟩, h⟩ := u
    cases w with
    | nil => exact h
    | cons x w => exact α.valid_of_cons h⟩

theorem Mono.ext {α : Alph ι Λ X} {u v : α.Mono} (h : u.val = v.val) : u = v := Subtype.ext h

/-- Length of a monomial. -/
abbrev Mono.len {α : Alph ι Λ X} (u : α.Mono) : ℕ := u.val.1.length

/-- Left index of a monomial. -/
abbrev Mono.st {α : Alph ι Λ X} (u : α.Mono) : ι := α.start u.val.1 u.val.2

/-- Factor of the first letter of a monomial. -/
abbrev Mono.hd {α : Alph ι Λ X} (u : α.Mono) : Option Λ := α.hd u.val.1

/-- Strip a leading `l`-letter. -/
noncomputable def Mono.strip [DecidableEq Λ] {α : Alph ι Λ X} (l : Λ) (u : α.Mono) : α.Mono :=
  if u.hd = some l then u.tail else u

theorem Mono.strip_of_hd_ne [DecidableEq Λ] {α : Alph ι Λ X} {l : Λ} {u : α.Mono} (h : u.hd ≠ some l) :
    u.strip l = u := by
  simp [Mono.strip, h]

theorem Mono.hd_strip_ne [DecidableEq Λ] {α : Alph ι Λ X} (l : Λ) (u : α.Mono) : (u.strip l).hd ≠ some l := by
  obtain ⟨⟨w, i⟩, h⟩ := u
  by_cases hh : Mono.hd (α := α) ⟨(w, i), h⟩ = some l
  · simp only [Mono.strip, hh]
    cases w with
    | nil => simp [Mono.hd, Alph.hd] at hh
    | cons x w =>
        have hv := (α.valid_cons).1 h
        simp only [Mono.hd, Alph.hd_cons, Option.some.injEq] at hh
        simpa [Mono.tail, Mono.hd, hh] using hv.2.2
  · simp only [Mono.strip, hh]
    exact hh

end Alph

/-! ### Bergman's module `N` -/

namespace NF

variable {ι Λ X : Type*} [DecidableEq ι] [DecidableEq Λ] (α : Alph ι Λ X) (k : Type*) [CommRing k]

/-- `N = k^{(monomials)}`. -/
abbrev N : Type _ := α.Mono →₀ k

/-- The basis vector of `(w, i)` (zero if `(w, i)` is not valid). -/
noncomputable def sgl (w : List X) (i : ι) : N α k :=
  if h : α.Valid w i then Finsupp.single ⟨(w, i), h⟩ 1 else 0

theorem sgl_val (u : α.Mono) : sgl α k u.val.1 u.val.2 = Finsupp.single u 1 := by
  unfold sgl
  split_ifs with h
  · rfl
  · exact absurd u.property h

variable {α k}
variable (A : Λ → Type*) [∀ l, Ring (A l)] [∀ l, Algebra k (A l)]

/-- The index type of the homogeneous basis of `A l`: the idempotents `εᵢ` and the `l`-letters. -/
abbrev BIdx (α : Alph ι Λ X) (l : Λ) : Type _ := ι ⊕ {x : X // α.fac x = l}

/-- Left index of a basis element. -/
def lIdx {α : Alph ι Λ X} {l : Λ} : BIdx α l → ι
  | .inl i => i
  | .inr x => α.src x.val

/-- Right index of a basis element. -/
def rIdx {α : Alph ι Λ X} {l : Λ} : BIdx α l → ι
  | .inl i => i
  | .inr x => α.tgt x.val

omit [DecidableEq ι] [DecidableEq Λ] in
@[simp] theorem lIdx_inl {α : Alph ι Λ X} {l : Λ} (i : ι) : lIdx (α := α) (l := l) (.inl i) = i := rfl
omit [DecidableEq ι] [DecidableEq Λ] in
@[simp] theorem rIdx_inl {α : Alph ι Λ X} {l : Λ} (i : ι) : rIdx (α := α) (l := l) (.inl i) = i := rfl
omit [DecidableEq ι] [DecidableEq Λ] in
@[simp] theorem lIdx_inr {α : Alph ι Λ X} {l : Λ} (x : {x : X // α.fac x = l}) :
    lIdx (.inr x) = α.src x.val := rfl
omit [DecidableEq ι] [DecidableEq Λ] in
@[simp] theorem rIdx_inr {α : Alph ι Λ X} {l : Λ} (x : {x : X // α.fac x = l}) :
    rIdx (.inr x) = α.tgt x.val := rfl

/-- Homogeneous bases of the factors. -/
structure HomBasis [Fintype ι] (α : Alph ι Λ X) (k : Type*) [CommRing k] (A : Λ → Type*) [∀ l, Ring (A l)]
    [∀ l, Algebra k (A l)] where
  /-- The basis of `A l`. -/
  B : ∀ l, Module.Basis (BIdx α l) k (A l)
  /-- `εᵢ τ = [i = lIdx τ] τ`. -/
  inl_mul : ∀ l i (τ : BIdx α l), B l (.inl i) * B l τ = if i = lIdx τ then B l τ else 0
  /-- `τ εⱼ = [j = rIdx τ] τ`. -/
  mul_inl : ∀ l j (τ : BIdx α l), B l τ * B l (.inl j) = if j = rIdx τ then B l τ else 0
  /-- `Σ εᵢ = 1`. -/
  sum_inl : ∀ l, ∑ i : ι, B l (.inl i) = 1

variable {A} [Fintype ι] (H : HomBasis α k A)

/-- `τ ⋆ (w, i)`: prepend the basis element `τ` of `A l` to the word `(w, i)`. -/
noncomputable def star {l : Λ} : BIdx α l → List X → ι → N α k
  | .inl j, w, i => if j = α.start w i then sgl α k w i else 0
  | .inr x, w, i => sgl α k (x.val :: w) i

/-- `Ψ_{(w,i)} : A l → N`, `τ ↦ τ ⋆ (w, i)`. -/
noncomputable def Psi (l : Λ) (w : List X) (i : ι) : A l →ₗ[k] N α k :=
  (H.B l).constr k fun τ => star τ w i

theorem Psi_B (l : Λ) (w : List X) (i : ι) (τ : BIdx α l) :
    Psi H l w i (H.B l τ) = star τ w i := by
  simp [Psi, Module.Basis.constr_basis]

omit [Fintype ι] in
theorem star_eq_zero_of_rIdx_ne {l : Λ} (τ : BIdx α l) {w : List X} {i : ι}
    (h : rIdx τ ≠ α.start w i) : star τ w i = (0 : N α k) := by
  rcases τ with j | ⟨x, hx⟩
  · simp only [star, rIdx] at h ⊢
    simp [h]
  · simp only [star, rIdx] at h ⊢
    have : ¬ α.Valid (x :: w) i := fun hv => h ((α.valid_cons).1 hv).2.1
    simp [sgl, this]

/-- `Ψ_{(w,i)} (v εⱼ) = 0` for `j ≠ start (w, i)`. -/
theorem Psi_mul_inl_of_ne (l : Λ) {w : List X} {i j : ι} (h : j ≠ α.start w i) (v : A l) :
    Psi H l w i (v * H.B l (.inl j)) = 0 := by
  have : (Psi H l w i).comp (LinearMap.mulRight k (H.B l (.inl j))) = 0 := by
    refine (H.B l).ext fun τ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.zero_apply]
    rw [H.mul_inl]
    split_ifs with hj
    · rw [Psi_B]
      exact star_eq_zero_of_rIdx_ne τ (hj ▸ h)
    · exact map_zero _
  exact LinearMap.congr_fun this v

/-- The action of `a ∈ A l` on the basis vector `(w, i)`. -/
noncomputable def actW (l : Λ) (a : A l) : List X → ι → N α k
  | [], i => Psi H l [] i (a * H.B l (.inl i))
  | x :: w, i =>
      if hx : α.fac x = l then Psi H l w i (a * H.B l (.inr ⟨x, hx⟩))
      else Psi H l (x :: w) i (a * H.B l (.inl (α.src x)))

theorem actW_add (l : Λ) (a b : A l) (w : List X) (i : ι) :
    actW H l (a + b) w i = actW H l a w i + actW H l b w i := by
  cases w with
  | nil => simp [actW, add_mul]
  | cons x w => by_cases hx : α.fac x = l <;> simp [actW, hx, add_mul]

theorem actW_smul (l : Λ) (c : k) (a : A l) (w : List X) (i : ι) :
    actW H l (c • a) w i = c • actW H l a w i := by
  cases w with
  | nil => simp [actW]
  | cons x w => by_cases hx : α.fac x = l <;> simp [actW, hx]

/-- `ρ_l (a)` as a `k`-linear endomorphism of `N`. -/
noncomputable def rhoL (l : Λ) (a : A l) : N α k →ₗ[k] N α k :=
  Finsupp.linearCombination k fun u : α.Mono => actW H l a u.val.1 u.val.2

theorem rhoL_single (l : Λ) (a : A l) (u : α.Mono) :
    rhoL H l a (Finsupp.single u 1) = actW H l a u.val.1 u.val.2 := by
  simp [rhoL]

theorem rhoL_sgl (l : Λ) (a : A l) (w : List X) (i : ι) (hv : α.Valid w i) :
    rhoL H l a (sgl α k w i) = actW H l a w i := by
  rw [show sgl α k w i = Finsupp.single ⟨(w, i), hv⟩ 1 from sgl_val α k ⟨(w, i), hv⟩]
  exact rhoL_single H l a ⟨(w, i), hv⟩

theorem actW_of_hd_ne (l : Λ) (a : A l) {w : List X} {i : ι} (hw : α.hd w ≠ some l) :
    actW H l a w i = Psi H l w i (a * H.B l (.inl (α.start w i))) := by
  cases w with
  | nil => rfl
  | cons x w =>
      have hx : α.fac x ≠ l := fun h => hw (by simp [h])
      simp [actW, hx]

omit [Fintype ι] in
theorem sgl_eq_zero {w : List X} {i : ι} (h : ¬ α.Valid w i) : sgl α k w i = 0 := by
  simp [sgl, h]

theorem Psi_eq_zero_of_not_valid (l : Λ) {w : List X} {i : ι} (hv : ¬ α.Valid w i) :
    Psi H l w i = 0 := by
  refine (H.B l).ext fun τ => ?_
  rw [Psi_B, LinearMap.zero_apply]
  rcases τ with j' | ⟨x', hx'⟩
  · simp [star, sgl_eq_zero hv]
  · simp only [star]
    exact sgl_eq_zero fun h' => hv (α.valid_of_cons h')

theorem Psi_mul_B (l : Λ) {w : List X} {i : ι} (τ : BIdx α l) (h : rIdx τ ≠ α.start w i)
    (v : A l) : Psi H l w i (v * H.B l τ) = 0 := by
  have hτ : H.B l τ = H.B l τ * H.B l (.inl (rIdx τ)) := by rw [H.mul_inl]; simp
  rw [hτ, ← mul_assoc, Psi_mul_inl_of_ne H l h]

/-- Key lemma: for `(w, i)` not starting with an `l`-letter, `ρ_l(a) Ψ_{(w,i)}(v) = Ψ_{(w,i)}(a v)`. -/
theorem rhoL_Psi (l : Λ) (a : A l) {w : List X} {i : ι} (hw : α.hd w ≠ some l) (v : A l) :
    rhoL H l a (Psi H l w i v) = Psi H l w i (a * v) := by
  by_cases hwv : α.Valid w i
  swap
  · simp [Psi_eq_zero_of_not_valid H l hwv]
  have : (rhoL H l a).comp (Psi H l w i) = (Psi H l w i).comp (LinearMap.mulLeft k a) := by
    refine (H.B l).ext fun τ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Psi_B]
    rcases τ with j | ⟨x, hx⟩
    · simp only [star]
      split_ifs with hj
      · rw [rhoL_sgl H l a w i hwv, actW_of_hd_ne H l a hw, hj]
      · rw [map_zero, Psi_mul_B H l (.inl j) hj]
    · simp only [star]
      by_cases hv : α.Valid (x :: w) i
      · rw [rhoL_sgl H l a _ i hv]
        simp [actW, hx]
      · rw [sgl_eq_zero hv, map_zero]
        have hne : α.tgt x ≠ α.start w i := fun h =>
          hv ((α.valid_cons).2 ⟨hwv, h, by simpa [hx] using hw⟩)
        exact (Psi_mul_B H l (.inr ⟨x, hx⟩) hne a).symm
  exact LinearMap.congr_fun this v

theorem actW_cases (l : Λ) {w : List X} {i : ι} (hv : α.Valid w i) :
    ∃ (w' : List X) (τ : BIdx α l), α.hd w' ≠ some l ∧ star τ w' i = sgl α k w i ∧
      lIdx τ = α.start w i ∧
      ∀ a : A l, actW H l a w i = Psi H l w' i (a * H.B l τ) := by
  cases w with
  | nil => exact ⟨[], .inl i, by simp, by simp [star], rfl, fun a => rfl⟩
  | cons x w =>
      by_cases hx : α.fac x = l
      · refine ⟨w, .inr ⟨x, hx⟩, ?_, rfl, rfl, fun a => by simp [actW, hx]⟩
        have := ((α.valid_cons).1 hv).2.2
        rwa [hx] at this
      · refine ⟨x :: w, .inl (α.src x), by simpa using hx, by simp [star], rfl, fun a => ?_⟩
        simp [actW, hx]

theorem rhoL_mul (l : Λ) (a b : A l) : rhoL H l (a * b) = rhoL H l a ∘ₗ rhoL H l b := by
  ext u : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, rhoL_single]
  obtain ⟨w', τ, hw', -, -, hact⟩ := actW_cases H l u.property
  rw [hact, hact, rhoL_Psi H l a hw', mul_assoc]

theorem rhoL_one (l : Λ) : rhoL H l 1 = LinearMap.id := by
  ext u : 2
  simp only [LinearMap.comp_apply, LinearMap.id_comp, Finsupp.lsingle_apply, rhoL_single]
  obtain ⟨w', τ, -, hst, -, hact⟩ := actW_cases H l u.property
  rw [hact, one_mul, Psi_B, hst, sgl_val]

theorem rhoL_add (l : Λ) (a b : A l) : rhoL H l (a + b) = rhoL H l a + rhoL H l b := by
  ext u : 2
  simp [rhoL_single, actW_add]

theorem rhoL_smul (l : Λ) (c : k) (a : A l) : rhoL H l (c • a) = c • rhoL H l a := by
  ext u : 2
  simp [rhoL_single, actW_smul]

/-- Bergman's `A l`-module structure on `N`, as an algebra map `A l → End_k N`. -/
noncomputable def rho (l : Λ) : A l →ₐ[k] Module.End k (N α k) where
  toFun := rhoL H l
  map_one' := rhoL_one H l
  map_mul' := rhoL_mul H l
  map_zero' := by simpa using rhoL_smul H l 0 0
  map_add' := rhoL_add H l
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, rhoL_smul, rhoL_one, Algebra.algebraMap_eq_smul_one]
    rfl

theorem rho_apply (l : Λ) (a : A l) : rho H l a = rhoL H l a := rfl

/-- `εⱼ` acts by projection onto the words starting at `j` (the same for every factor). -/
theorem rho_inl_single (l : Λ) (j : ι) (u : α.Mono) :
    rho H l (H.B l (.inl j)) (Finsupp.single u 1) =
      if j = u.st then Finsupp.single u 1 else 0 := by
  rw [rho_apply, rhoL_single]
  obtain ⟨w', τ, -, hst, hl, hact⟩ := actW_cases H l u.property
  change _ = if j = α.start u.val.1 u.val.2 then _ else _
  rw [hact, H.inl_mul, hl]
  split_ifs with h
  · rw [Psi_B, hst, sgl_val]
  · exact map_zero (Psi H l w' u.val.2)

/-- `εᵢ` acts the same way through every factor. -/
theorem rho_inl_eq (l l' : Λ) (i : ι) :
    rho H l (H.B l (.inl i)) = rho H l' (H.B l' (.inl i)) := by
  ext u : 2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [rho_inl_single, rho_inl_single]

theorem rho_inr_single (x : X) (u : α.Mono) (hu : u.hd ≠ some (α.fac x)) :
    rho H (α.fac x) (H.B (α.fac x) (.inr ⟨x, rfl⟩)) (Finsupp.single u 1) =
      sgl α k (x :: u.val.1) u.val.2 := by
  rw [rho_apply, rhoL_single, actW_of_hd_ne H _ _ hu, H.mul_inl]
  split_ifs with h
  · rw [Psi_B]; rfl
  · rw [map_zero]
    refine (sgl_eq_zero fun hv => h ?_).symm
    exact (((α.valid_cons).1 hv).2.1).symm

/-! ### The basis theorem -/

section Basis

variable {S : Type*} [Ring S] [Algebra k S] [Nonempty Λ]
  (β : ∀ l, A l →ₐ[k] S) (E : ι → S) (hE : ∀ l i, β l (H.B l (.inl i)) = E i)

/-- The value of a letter in `S`. -/
noncomputable def lv (x : X) : S := β (α.fac x) (H.B (α.fac x) (.inr ⟨x, rfl⟩))

omit [DecidableEq Λ] [Nonempty Λ] in
theorem lv_eq {x : X} {l : Λ} (h : α.fac x = l) :
    β l (H.B l (.inr ⟨x, h⟩)) = lv H β x := by
  subst h; rfl

/-- The value of a monomial in `S`: `x₁ ⋯ xₙ · εᵢ`. -/
noncomputable def ev (u : α.Mono) : S := (u.val.1.map (lv H β)).prod * E u.val.2

omit [DecidableEq Λ] in
omit [DecidableEq Λ] in
include hE in
theorem E_mul_E (i j : ι) : E i * E j = if i = j then E i else 0 := by
  obtain ⟨l⟩ := ‹Nonempty Λ›
  rw [← hE l i, ← hE l j, ← map_mul, H.inl_mul]
  by_cases h : i = j <;> simp [h]

omit [DecidableEq Λ] in
omit [DecidableEq Λ] [Nonempty Λ] in
include hE in
theorem E_mul_lv (i : ι) (x : X) : E i * lv H β x = if i = α.src x then lv H β x else 0 := by
  rw [← hE (α.fac x) i, lv, ← map_mul, H.inl_mul]
  by_cases h : i = α.src x <;> simp [h]

omit [DecidableEq Λ] in
omit [DecidableEq Λ] [Nonempty Λ] in
include hE in
theorem lv_mul_E (x : X) (j : ι) : lv H β x * E j = if j = α.tgt x then lv H β x else 0 := by
  rw [← hE (α.fac x) j, lv, ← map_mul, H.mul_inl]
  by_cases h : j = α.tgt x <;> simp [h]

omit [DecidableEq Λ] [Nonempty Λ] in
theorem ev_nil (i : ι) : ev H β E ⟨([], i), trivial⟩ = E i := by simp [ev]

omit [DecidableEq Λ] [Nonempty Λ] in
theorem ev_cons (x : X) (u : α.Mono) (h1 : α.tgt x = α.start u.val.1 u.val.2)
    (h2 : α.hd u.val.1 ≠ some (α.fac x)) :
    ev H β E (Alph.Mono.cons x u h1 h2) = lv H β x * ev H β E u := by
  simp [ev, Alph.Mono.cons, mul_assoc]

omit [DecidableEq Λ] in
include hE in
theorem E_mul_ev (j : ι) (u : α.Mono) :
    E j * ev H β E u = if j = u.st then ev H β E u else 0 := by
  obtain ⟨⟨w, i⟩, hv⟩ := u
  cases w with
  | nil =>
      simp only [ev, List.map_nil, List.prod_nil, one_mul, E_mul_E H β E hE, Alph.Mono.st,
        Alph.start_nil]
      split_ifs with h <;> simp [h]
  | cons x w =>
      simp only [ev, List.map_cons, List.prod_cons, ← mul_assoc, E_mul_lv H β E hE,
        Alph.Mono.st, Alph.start_cons]
      split_ifs <;> simp

/-! The word map is injective on `N` coordinates: `γ`-images separate monomials. -/
section Rep

variable (γ : S →ₐ[k] Module.End k (N α k)) (hγ : ∀ l a, γ (β l a) = rho H l a)

/-- The empty monomial at `i`. -/
def nilMono (i : ι) : α.Mono := ⟨([], i), trivial⟩

/-- `Σᵢ (∅, i)`. -/
noncomputable def v0 : N α k := ∑ i : ι, Finsupp.single (nilMono (α := α) i) 1

include hγ

include hE in
theorem γ_E_single (i : ι) (u : α.Mono) :
    γ (E i) (Finsupp.single u 1) = if i = u.st then Finsupp.single u 1 else 0 := by
  obtain ⟨l⟩ := ‹Nonempty Λ›
  rw [← hE l i, hγ, rho_inl_single]

omit [Nonempty Λ] in
theorem γ_lv_single (x : X) (u : α.Mono) (hu : u.hd ≠ some (α.fac x)) :
    γ (lv H β x) (Finsupp.single u 1) = sgl α k (x :: u.val.1) u.val.2 := by
  rw [lv, hγ, rho_inr_single]
  exact hu

omit [Nonempty Λ] in
theorem γ_prod (i : ι) : ∀ (w : List X) (hv : α.Valid w i),
    γ ((w.map (lv H β)).prod) (Finsupp.single (nilMono i) 1) = Finsupp.single ⟨(w, i), hv⟩ 1
  | [], _ => by simp [nilMono]
  | x :: w, hv => by
      have hw := α.valid_of_cons hv
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, γ_prod i w hw]
      have := γ_lv_single H β γ hγ x ⟨(w, i), hw⟩ ((α.valid_cons).1 hv).2.2
      exact this.trans (sgl_val α k ⟨(x :: w, i), hv⟩)

include hE in
theorem γ_E_v0 (i : ι) : γ (E i) (v0 (α := α) (k := k)) = Finsupp.single (nilMono i) 1 := by
  rw [v0, map_sum]
  simp_rw [γ_E_single H β E hE γ hγ]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [nilMono, Alph.Mono.st, Ne.symm hb])
    (by simp)]
  simp [nilMono, Alph.Mono.st]

include hE in
theorem γ_ev_v0 (u : α.Mono) :
    γ (ev H β E u) (v0 (α := α) (k := k)) = Finsupp.single u 1 := by
  rw [ev, map_mul, mul_apply_eq_comp, γ_E_v0 H β E hE γ hγ, γ_prod H β γ hγ _ _ u.property]

include hE in
theorem ev_linearIndependent : LinearIndependent k (ev H β E) := by
  have h : (LinearMap.applyₗ (v0 (α := α) (k := k)) ∘ₗ γ.toLinearMap) ∘ ev H β E =
      fun u => Finsupp.single u (1 : k) := by
    funext u
    simp [γ_ev_v0 H β E hE γ hγ]
  apply LinearIndependent.of_comp (LinearMap.applyₗ (v0 (α := α) (k := k)) ∘ₗ γ.toLinearMap)
  rw [h]
  exact Finsupp.linearIndependent_single_one _ _

end Rep

/-- The `k`-span of the monomials. -/
noncomputable def W : Submodule k S := Submodule.span k (Set.range (ev H β E))

omit [DecidableEq Λ] [Nonempty Λ] in
theorem ev_mem_W (u : α.Mono) : ev H β E u ∈ W H β E := Submodule.subset_span ⟨u, rfl⟩

omit [DecidableEq Λ] in
include hE in
theorem B_mul_ev_mem_of_hd_ne (l : Λ) (τ : BIdx α l) (u : α.Mono) (hu : u.hd ≠ some l) :
    β l (H.B l τ) * ev H β E u ∈ W H β E := by
  rcases τ with j | ⟨x, hx⟩
  · rw [hE, E_mul_ev H β E hE]
    split_ifs
    · exact ev_mem_W H β E u
    · exact zero_mem _
  · rw [lv_eq H β hx]
    by_cases ht : α.tgt x = α.start u.val.1 u.val.2
    · have h2 : α.hd u.val.1 ≠ some (α.fac x) := by rw [hx]; exact hu
      rw [← ev_cons H β E x u ht h2]
      exact ev_mem_W H β E _
    · have : ev H β E u = E u.st * ev H β E u := by rw [E_mul_ev H β E hE]; simp
      rw [this, ← mul_assoc, lv_mul_E H β E hE]
      simp [show u.st ≠ α.tgt x from fun h => ht h.symm]

omit [DecidableEq Λ] in
include hE in
theorem mul_ev_mem_of_hd_ne (l : Λ) (v : A l) (u : α.Mono) (hu : u.hd ≠ some l) :
    β l v * ev H β E u ∈ W H β E := by
  rw [← (H.B l).linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
    Finset.sum_mul]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [map_smul, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (B_mul_ev_mem_of_hd_ne H β E hE l τ u hu)

omit [DecidableEq Λ] in
include hE in
theorem mul_ev_mem (l : Λ) (v : A l) (u : α.Mono) : β l v * ev H β E u ∈ W H β E := by
  by_cases hu : u.hd = some l
  swap
  · exact mul_ev_mem_of_hd_ne H β E hE l v u hu
  obtain ⟨⟨w, i⟩, hv⟩ := u
  cases w with
  | nil => simp [Alph.Mono.hd] at hu
  | cons y w =>
      have hy : α.fac y = l := by simpa [Alph.Mono.hd] using hu
      have hw := α.valid_of_cons hv
      have hev : ev H β E ⟨(y :: w, i), hv⟩ = β l (H.B l (.inr ⟨y, hy⟩)) * ev H β E ⟨(w, i), hw⟩ := by
        rw [lv_eq H β hy]; simp [ev, mul_assoc]
      rw [hev, ← mul_assoc, ← map_mul]
      refine mul_ev_mem_of_hd_ne H β E hE l _ _ ?_
      have := ((α.valid_cons).1 hv).2.2
      simpa [Alph.Mono.hd, hy] using this

omit [DecidableEq Λ] in
include hE in
theorem mul_mem_W (l : Λ) (v : A l) {s : S} (hs : s ∈ W H β E) : β l v * s ∈ W H β E := by
  induction hs using Submodule.span_induction with
  | mem t ht => obtain ⟨u, rfl⟩ := ht; exact mul_ev_mem H β E hE l v u
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

/-- The subalgebra of elements whose left multiplication preserves `W`. -/
noncomputable def stab : Subalgebra k S where
  carrier := {s | ∀ t ∈ W H β E, s * t ∈ W H β E}
  mul_mem' {a b} ha hb t ht := by rw [mul_assoc]; exact ha _ (hb t ht)
  add_mem' {a b} ha hb t ht := by rw [add_mul]; exact add_mem (ha t ht) (hb t ht)
  algebraMap_mem' c t ht := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact Submodule.smul_mem _ c ht

omit [DecidableEq Λ] in
include hE in
theorem one_mem_W : (1 : S) ∈ W H β E := by
  obtain ⟨l⟩ := ‹Nonempty Λ›
  have h1 : (1 : S) = ∑ i : ι, ev H β E (nilMono i) := by
    rw [← map_one (β l), ← H.sum_inl l, map_sum]
    simp [hE, ev, nilMono]
  rw [h1]
  exact Submodule.sum_mem _ fun i _ => ev_mem_W H β E _

omit [DecidableEq Λ] in
include hE in
theorem W_eq_top (hgen : Algebra.adjoin k (⋃ l, Set.range (β l)) = ⊤) : W H β E = ⊤ := by
  have hle : Algebra.adjoin k (⋃ l, Set.range (β l)) ≤ stab H β E := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨l, rfl⟩, ⟨v, rfl⟩⟩ t ht
    exact mul_mem_W H β E hE l v ht
  rw [eq_top_iff]
  intro s _
  have hs : s ∈ stab H β E := hle (hgen ▸ Algebra.mem_top)
  simpa using hs 1 (one_mem_W H β E hE)

/-- **Bergman's normal form** (Prop. 4.1): the monomials are a `k`-basis of `S`. -/
noncomputable def basisOfRep (γ : S →ₐ[k] Module.End k (N α k))
    (hγ : ∀ l a, γ (β l a) = rho H l a) (hgen : Algebra.adjoin k (⋃ l, Set.range (β l)) = ⊤) :
    Module.Basis α.Mono k S :=
  Module.Basis.mk (ev_linearIndependent H β E hE γ hγ)
    (by rw [← W, W_eq_top H β E hE hgen])

theorem basisOfRep_apply (γ : S →ₐ[k] Module.End k (N α k))
    (hγ : ∀ l a, γ (β l a) = rho H l a) (hgen : Algebra.adjoin k (⋃ l, Set.range (β l)) = ⊤)
    (u : α.Mono) : basisOfRep H β E hE γ hγ hgen u = ev H β E u :=
  Module.Basis.mk_apply _ _ _

end Basis

end NF

end CoprodWords

end DartLean
