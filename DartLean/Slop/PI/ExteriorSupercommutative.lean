module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

universe u v

namespace DartLean

namespace ExteriorSuper

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

open ExteriorAlgebra

/-! # Supercommutativity of the exterior algebra, and its commutator identity

Mathlib knows `ι v * ι w + ι w * ι v = 0` (`ExteriorAlgebra.ι_add_mul_swap`) and that `⋀ M` is
generated as an algebra by `ι '' M` (`CliffordAlgebra.adjoin_range_ι`), but not the graded
commutation rule that follows.  This file supplies it in the elementary "monomial" form:

* `mono l = ι v₁ ⋯ ι v_k` for `l : List M`;
* `ExteriorSuper.mono_mul_mono` — `mono l · mono l' = (-1)^{|l|·|l'|} • (mono l' · mono l)`;
* `ExteriorSuper.span_range_mono` — the monomials span `⋀ M` over `R`;
* `ExteriorSuper.mono_central_of_even` — an **even**-length monomial is central;
* `ExteriorSuper.commutator_central` — **every commutator of `⋀ M` is central**, i.e. `⋀ M` is
  Lie nilpotent of index `2`: `[[x, y], z] = 0`.

The last statement is DART's recorded reason for `RING_000159` (`PROP_000051`): *"It satisfies the
commutator identity `[X, [Y, Z]] = 0` for all `X, Y, Z`"*.  The argument is the classical one:
writing `x = x₀ + x₁` in even and odd parts, `[x, y] = [x₁, y₁] = 2 x₁ y₁` is even, hence central.
Here it is run on monomials and extended by linearity, which avoids having to build the `ℤ/2`
grading. -/

/-- The monomial `ι v₁ * ⋯ * ι v_k`. -/
noncomputable def mono (l : List M) : ExteriorAlgebra R M := (l.map (ι R)).prod

@[simp] theorem mono_nil : mono (R := R) ([] : List M) = 1 := rfl

theorem mono_cons (v : M) (l : List M) : mono (R := R) (v :: l) = ι R v * mono l := by
  simp [mono]

theorem mono_append (l l' : List M) :
    mono (R := R) (l ++ l') = mono l * mono l' := by
  simp [mono, List.map_append, List.prod_append]

/-- Moving a single generator past a monomial costs one sign per letter. -/
theorem ι_mul_mono (v : M) (l : List M) :
    ι R v * mono l = ((-1 : R) ^ l.length) • (mono l * ι R v) := by
  induction l with
  | nil => simp [mono]
  | cons w t ih =>
    have hsw : ι R v * ι R w = -(ι R w * ι R v) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w)
    rw [mono_cons, ← mul_assoc, hsw, neg_mul, mul_assoc, ih, List.length_cons, pow_succ,
      mul_smul_comm, ← smul_mul_assoc, ← smul_mul_assoc, ← mul_assoc]
    simp only [smul_mul_assoc]
    module

/-- **Graded commutativity on monomials.** -/
theorem mono_mul_mono (l l' : List M) :
    mono (R := R) l * mono l' = ((-1 : R) ^ (l.length * l'.length)) • (mono l' * mono l) := by
  induction l with
  | nil => simp
  | cons v t ih =>
    rw [mono_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, ι_mul_mono, smul_mul_assoc,
      smul_smul, mul_assoc, ← mono_cons, List.length_cons]
    congr 1
    ring

/-- The monomials form a submonoid (`mono [] = 1`, `mono l * mono l' = mono (l ++ l')`). -/
noncomputable def monoSubmonoid : Submonoid (ExteriorAlgebra R M) where
  carrier := Set.range (mono (R := R))
  one_mem' := ⟨[], rfl⟩
  mul_mem' := by
    rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩
    exact ⟨l ++ l', mono_append l l'⟩

/-- The monomials span `⋀ M` over `R`. -/
theorem span_range_mono :
    Submodule.span R (Set.range (mono (R := R) (M := M))) = ⊤ := by
  have h1 : Algebra.adjoin R (Set.range (ι R (M := M))) = ⊤ :=
    CliffordAlgebra.adjoin_range_ι
  have h2 : Submonoid.closure (Set.range (ι R (M := M))) ≤ monoSubmonoid (R := R) := by
    rw [Submonoid.closure_le]
    rintro _ ⟨v, rfl⟩
    exact ⟨[v], by simp [mono]⟩
  have h3 : (⊤ : Submodule R (ExteriorAlgebra R M))
      = Submodule.span R (Submonoid.closure (Set.range (ι R (M := M))) : Set _) := by
    rw [← Algebra.adjoin_eq_span, h1]
    rfl
  refine top_le_iff.mp ?_
  rw [h3]
  exact Submodule.span_le.mpr fun x hx => Submodule.subset_span (h2 hx)

theorem mem_span_mono (x : ExteriorAlgebra R M) :
    x ∈ Submodule.span R (Set.range (mono (R := R) (M := M))) := by
  rw [span_range_mono]; trivial

/-- **An even-length monomial is central.** -/
theorem mono_central_of_even {l : List M} (h : Even l.length) (x : ExteriorAlgebra R M) :
    mono (R := R) l * x = x * mono l := by
  induction (mem_span_mono (R := R) x) using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l', rfl⟩ := hy
    rw [mono_mul_mono, (h.mul_right _).neg_one_pow, one_smul]
  | zero => rw [mul_zero, zero_mul]
  | add a b _ _ ha hb => rw [mul_add, add_mul, ha, hb]
  | smul c a _ ha => rw [mul_smul_comm, smul_mul_assoc, ha]

/-- The centre of `⋀ M`, as an `R`-submodule. -/
def Zc (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M] :
    Submodule R (ExteriorAlgebra R M) where
  carrier := {a | ∀ b, b * a = a * b}
  zero_mem' := by intro b; rw [mul_zero, zero_mul]
  add_mem' := by
    intro a b ha hb c
    rw [mul_add, add_mul, ha, hb]
  smul_mem' := by
    intro c a ha b
    rw [mul_smul_comm, smul_mul_assoc, ha]

theorem mem_Zc {a : ExteriorAlgebra R M} : a ∈ Zc R M ↔ ∀ b, b * a = a * b := Iff.rfl

/-- The commutator of two monomials is central: it is either `0` (when `|l|·|l'|` is even) or
`2·mono (l ++ l')`, whose length `|l| + |l'|` is then even. -/
theorem comm_mono_mono_mem (l l' : List M) :
    mono (R := R) l * mono l' - mono l' * mono l ∈ Zc R M := by
  rcases Nat.even_or_odd (l.length * l'.length) with he | ho
  · have h : mono (R := R) l * mono l' = mono l' * mono l := by
      rw [mono_mul_mono, he.neg_one_pow, one_smul]
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · have hl : Odd l.length := (Nat.odd_mul.mp ho).1
    have hl' : Odd l'.length := (Nat.odd_mul.mp ho).2
    have hsum : Even (l ++ l').length := by
      rw [List.length_append]; exact hl.add_odd hl'
    have hswap : mono (R := R) l' * mono l = -(mono l * mono l') := by
      rw [mono_mul_mono l' l,
        show l'.length * l.length = l.length * l'.length from Nat.mul_comm _ _,
        ho.neg_one_pow, neg_one_smul]
    have hcen : mono (R := R) (l ++ l') ∈ Zc R M :=
      mem_Zc.mpr fun b => (mono_central_of_even hsum b).symm
    have hval : mono (R := R) l * mono l' - mono l' * mono l = (2 : R) • mono (l ++ l') := by
      rw [hswap, sub_neg_eq_add, mono_append]
      module
    rw [hval]
    exact Submodule.smul_mem _ _ hcen

theorem comm_mono_mem (l : List M) (y : ExteriorAlgebra R M) :
    mono (R := R) l * y - y * mono l ∈ Zc R M := by
  induction (mem_span_mono (R := R) y) using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨l', rfl⟩ := hb
    exact comm_mono_mono_mem l l'
  | zero => simp
  | add a b _ _ ha hb =>
    have h : mono (R := R) l * (a + b) - (a + b) * mono l
        = (mono l * a - a * mono l) + (mono l * b - b * mono l) := by noncomm_ring
    rw [h]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have h : mono (R := R) l * (c • a) - (c • a) * mono l = c • (mono l * a - a * mono l) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [h]; exact Submodule.smul_mem _ c ha

theorem comm_mem (x y : ExteriorAlgebra R M) : x * y - y * x ∈ Zc R M := by
  induction (mem_span_mono (R := R) x) using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, rfl⟩ := ha
    exact comm_mono_mem l y
  | zero => simp
  | add a b _ _ ha hb =>
    have h : (a + b) * y - y * (a + b) = (a * y - y * a) + (b * y - y * b) := by noncomm_ring
    rw [h]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have h : (c • a) * y - y * (c • a) = c • (a * y - y * a) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    rw [h]; exact Submodule.smul_mem _ c ha

/-- **In an exterior algebra every commutator is central** — the Grassmann algebra is Lie
nilpotent of index `2`, i.e. it satisfies `[[x, y], z] = 0`. -/
theorem commutator_central (x y z : ExteriorAlgebra R M) :
    (x * y - y * x) * z = z * (x * y - y * x) :=
  (mem_Zc.mp (comm_mem x y) z).symm

end ExteriorSuper

end DartLean
