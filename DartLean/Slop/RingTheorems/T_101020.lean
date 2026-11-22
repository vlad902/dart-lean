module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.RingProperties.P_24.Def
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

namespace FPFSocle

variable {R : Type u} [Ring R]

/-- **Semilocal case.** A left FPF semilocal ring has no infinite independent family
of nonzero two-sided ideals. With `bₑ` the projections of `exists_proj`, `A = {y | I y = 0}` and
`Tₙ = {m | n ≤ m}`, the left ideals `Dₙ = A + J + R b_{Tₙ}` descend strictly
(`x b_{Tₙ} = x` for `0 ≠ x ∈ I n`, while `x` kills `A` and `R b_{Tₙ₊₁}`, and `x = x t` with
`t ∈ J` forces `x = 0`), contradicting DCC on the left ideals of `R ⧸ J`. -/
theorem no_infinite_indep_of_P_24 (hfpf : P_79.left R) (hsl : P_24 R) (I : ℕ → Ideal R)
    (hrc : ∀ n, RightClosed (I n)) (h0 : ∀ n, I n ≠ ⊥) : ¬ iSupIndep I := by
  intro hind
  choose b hb using exists_proj hfpf hrc hind
  have hf := fun j x (hx : x ∈ I j) => proj_facts hrc b hb j hx
  let T : ℕ → Set ℕ := fun n => {m | n ≤ m}
  let J := Ring.jacobson R
  let D : ℕ → Ideal R := fun n => annFamily hrc ⊔ J ⊔ Ideal.span {b (T n)}
  have hJD : ∀ n, J ≤ D n := fun n => le_sup_left.trans' le_sup_right
  have hle : ∀ n, D (n + 1) ≤ D n := fun n => by
    refine sup_le (le_sup_left) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    have hA : b (T (n + 1)) - b (T (n + 1)) * b (T n) ∈ annFamily hrc :=
      fun j x hx => ((hf j x hx).1 (T (n + 1)) (T n)
        (fun m (hm : n + 1 ≤ m) => (by omega : n ≤ m))).1
    have := add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hA) : _ ∈ D n)
      (Submodule.mem_sup_right (Ideal.mul_mem_left _ (b (T (n + 1)))
        (Ideal.mem_span_singleton_self _)) : _ ∈ D n)
    simpa using this
  have hnot : ∀ n, b (T n) ∉ D (n + 1) := fun n hmem => by
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨a, ha, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h0 n)
    have h1 : x * b (T n) = x := (hb _ n x hx).1 (le_refl n)
    have h2 : x * a = 0 := ha n x hx
    have h3 : x * (r * b (T (n + 1))) = 0 := by
      rw [← mul_assoc]
      exact (hb _ n _ (hrc n x hx r)).2 (fun h : n + 1 ≤ n => by omega)
    have hxt : x * (1 - t) = 0 := by
      have : x = x * t := by
        rw [← hyz, mul_add, mul_add, h2, h3] at h1
        simpa using h1.symm
      rw [mul_sub, mul_one, ← this, sub_self]
    have hu : IsUnit (1 - t) := by
      have := (mem_jacobson_iff_isUnit.mp ht) (-1) 1
      simpa [sub_eq_add_neg] using this
    exact hx0 ((hu.mul_left_eq_zero).mp hxt)
  -- Push the chain into `R ⧸ J`.
  let π := Ideal.Quotient.mk J
  let D' : ℕ → Ideal (R ⧸ J) := fun n => Ideal.map π (D n)
  have hanti : ∀ n, D' (n + 1) < D' n := fun n => by
    refine lt_of_le_of_ne (Ideal.map_mono (hle n)) fun heq => hnot n ?_
    have : π (b (T n)) ∈ D' (n + 1) := heq ▸ Ideal.mem_map_of_mem π
      (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨y, hy, hyb⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp this
    have : b (T n) - y ∈ J := Ideal.Quotient.eq.mp hyb.symm
    simpa using add_mem (hJD (n + 1) this) hy
  have : WellFoundedLT (Ideal (R ⧸ J)) := hsl
  exact (wellFounded_lt (α := Ideal (R ⧸ J))).not_rel_apply_succ D' |>.elim fun n h => h (hanti n)

/-- Left FPF ∧ semilocal ⟹ f.g. left socle (`fg_socle` with `no_infinite_indep_of_P_24`). -/
theorem fg_socle_of_P_24 (hfpf : P_79.left R) (hsl : P_24 R) : (Ring.socle R).FG :=
  fg_socle hfpf fun I hI =>
    no_infinite_indep_of_P_24 hfpf hsl I (fun n => (hI n).2.1) fun n => (hI n).2.2.1

end FPFSocle

/-! # `T_101020` — left FPF ∧ semilocal ⟹ finitely generated left socle

No citation: this project's own proof. The FPF literature (Faith–Page, *FPF Ring Theory*, 1984;
Faticoni's semiperfect FPF papers) has no statement for semilocal (non-semiperfect) left FPF rings.

**Proof** (`FPFSocle.fg_socle_of_P_24`). By `FPFSocle.fg_socle` it suffices to rule
out an independent sequence of nonzero two-sided ideals `I j`. The FPF test gives projections
`b_E` (`x b_E = x` on `I j`, `j ∈ E`, and `0` for `j ∉ E`). With `A = {y | I y = 0}`, `J` the
Jacobson radical and `Tₙ = {m ≥ n}`, the left ideals `A + J + R b_{Tₙ}` form a strictly
descending chain: `b_{Tₙ₊₁} ≡ b_{Tₙ₊₁} b_{Tₙ} (mod A)`, and if `b_{Tₙ} = a + t + r b_{Tₙ₊₁}`
then any `x ∈ I n` satisfies `x = x t`, so `x (1 − t) = 0` and `x = 0`. Their images in the
Artinian ring `R ⧸ J` descend strictly too: contradiction.
-/

variable {R : Type u} [Ring R]

/-- **T_101020** (side codes `2:79 ∧ 0:24 ⟹ 2:99`). -/
@[dart_ring_theorem]
theorem T_101020 : P_79.left R ∧ P_24 R → P_99.left R :=
  fun ⟨h79, h24⟩ => FPFSocle.fg_socle_of_P_24 h79 h24

/-- **T_101020, mirror** (side codes `3:79 ∧ 0:24 ⟹ 3:99`). -/
theorem T_101020_right : P_79.right R ∧ P_24 R → P_99.right R :=
  fun ⟨h79, h24⟩ => T_101020 (R := Rᵐᵒᵖ) ⟨h79, P_24.symmetric h24⟩

end DartLean
