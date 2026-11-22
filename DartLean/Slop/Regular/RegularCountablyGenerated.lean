module

public import DartLean.Slop.Modules.CountablyGeneratedModule
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

namespace DartLean

/-! # Kaplansky's Lemma 1: a countably generated ideal of a regular ring is projective

I. Kaplansky, *On the dimension of modules and algebras X: A right hereditary ring which is not
left hereditary*, Nagoya Math. J. **13** (1958), 85–88, Lemma 1:

> Let `R` be a regular ring.  Then every countably generated right ideal `I` in `R` is projective.

(Stated here, as everywhere in this repo, for **left** ideals; apply it to `Rᵐᵒᵖ` for the right-hand
version.)  `DartLean.projective_of_countable_of_vonNeumannRegular`
(`DartLean/Slop/Regular/VonNeumannRegular.lean`, DART's `LOG_000574`) is the special case in which the *ring* is
countable; the only use countability was put to there was to enumerate the ideal, and enumerating a
countable **generating set** does just as well — if `x = ∑ rₘ aₘ` is a finite combination of
generators and `aₘ * eₙ = aₘ` for `m ≤ n`, then `x * eₙ = x`.  The proof below is that one, with
the enumeration weakened. -/

universe u

variable {R : Type u} [Ring R]

/-- **Kaplansky's Lemma 1.**  In a von Neumann regular ring, a left ideal admitting a countable
family of generators `a : ℕ → R` is projective. -/
theorem projective_of_span_range_of_vonNeumannRegular
    (hreg : IsVonNeumannRegular R) (I : Ideal R) (a : ℕ → R)
    (hmemI : ∀ n, a n ∈ I) (hspan : Submodule.span R (Set.range a) = I) :
    Module.Projective R I := by
  classical
  -- an idempotent generator for any finitely generated left ideal
  have hfg : ∀ (b : R) (n : ℕ),
      (Ideal.span {b} ⊔ Ideal.span {a (n + 1)} : Ideal R).FG :=
    fun b n => (Submodule.fg_span_singleton b).sup (Submodule.fg_span_singleton _)
  have hgen : ∀ (b : R) (n : ℕ),
      ∃ g ∈ (Ideal.span {b} ⊔ Ideal.span {a (n + 1)} : Ideal R),
        ∀ x ∈ (Ideal.span {b} ⊔ Ideal.span {a (n + 1)} : Ideal R), x * g = x :=
    fun b n => exists_idempotent_gen_of_vonNeumannRegular hreg _ (hfg b n)
  choose g hgmem hggen using hgen
  obtain ⟨e0, he0mem, he0gen⟩ :=
    exists_idempotent_gen_of_vonNeumannRegular hreg (Ideal.span {a 0})
      (Submodule.fg_span_singleton _)
  obtain ⟨e, he0, hesucc⟩ : ∃ e : ℕ → R, e 0 = e0 ∧
      ∀ n, e (n + 1) = e n + g (e n) n - g (e n) n * e n :=
    ⟨fun n => Nat.rec e0 (fun n b => b + g b n - g b n * b) n, rfl, fun _ => rfl⟩
  set J : ℕ → Ideal R :=
    fun n => Ideal.span {e n} ⊔ Ideal.span {a (n + 1)} with hJdef
  have hJ_mem_left : ∀ n, e n ∈ J n := fun n =>
    Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hJ_mem_right : ∀ n, a (n + 1) ∈ J n := fun n =>
    Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hgJ : ∀ n, g (e n) n ∈ J n := fun n => hgmem (e n) n
  have hgfix : ∀ n, ∀ x ∈ J n, x * g (e n) n = x := fun n => hggen (e n) n
  have hfixsucc : ∀ n, ∀ x ∈ J n, x * e (n + 1) = x := by
    intro n x hx
    have hxg : x * g (e n) n = x := hgfix n x hx
    rw [hesucc n]
    calc x * (e n + g (e n) n - g (e n) n * e n)
        = x * e n + x * g (e n) n - x * g (e n) n * e n := by noncomm_ring
      _ = x := by rw [hxg]; abel
  have hefix : ∀ n, e n * g (e n) n = e n := fun n => hgfix n _ (hJ_mem_left n)
  have hinv : ∀ n, e n * e n = e n ∧ e n ∈ I ∧ ∀ m ≤ n, a m * e n = a m := by
    intro n
    induction n with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · rw [he0]; exact he0gen e0 he0mem
        · rw [he0]
          have : (Ideal.span {a 0} : Ideal R) ≤ I := by
            rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmemI 0
          exact this he0mem
        · intro m hm
          obtain rfl : m = 0 := Nat.le_zero.mp hm
          rw [he0]
          exact he0gen _ (Ideal.mem_span_singleton_self _)
    | succ n ih =>
        obtain ⟨hidem, hmemI', hfix⟩ := ih
        have hJle : J n ≤ I := by
          refine sup_le ?_ ?_
          · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmemI'
          · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmemI (n + 1)
        refine ⟨?_, ?_, ?_⟩
        · have h1 : e n * e (n + 1) = e n := hfixsucc n _ (hJ_mem_left n)
          have h2 : g (e n) n * e (n + 1) = g (e n) n := hfixsucc n _ (hgJ n)
          calc e (n + 1) * e (n + 1)
              = (e n + g (e n) n - g (e n) n * e n) * e (n + 1) := by rw [hesucc n]
            _ = e n * e (n + 1) + g (e n) n * e (n + 1)
                  - g (e n) n * (e n * e (n + 1)) := by noncomm_ring
            _ = e n + g (e n) n - g (e n) n * e n := by rw [h1, h2]
            _ = e (n + 1) := (hesucc n).symm
        · rw [hesucc n]
          exact I.sub_mem (I.add_mem hmemI' (hJle (hgJ n)))
            (by simpa [smul_eq_mul] using I.smul_mem (g (e n) n) hmemI')
        · intro m hm
          refine hfixsucc n _ ?_
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hm) with hlt | rfl
          · refine Submodule.mem_sup_left ?_
            rw [← hfix m (Nat.lt_succ_iff.mp hlt)]
            exact Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩
          · exact hJ_mem_right n
  have hmono : ∀ n m, n ≤ m → e n * e m = e n := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact (hinv n).1
    | succ m hm ih =>
        have hge : e m * e (m + 1) = e m := hfixsucc m _ (hJ_mem_left m)
        rw [← ih, mul_assoc, hge, ih]
  refine projective_of_idempotent_chain I e (fun n => (hinv n).1) (fun n => (hinv n).2.1) ?_ ?_ ?_
  · intro n
    have hidem := (hinv n).1
    have h : e n * g (e n) n = e n := hefix n
    calc e (n + 1) * e n = (e n + g (e n) n - g (e n) n * e n) * e n := by rw [hesucc n]
      _ = e n * e n + g (e n) n * e n - g (e n) n * (e n * e n) := by noncomm_ring
      _ = e n := by rw [hidem]; abel
  · exact fun n => hfixsucc n _ (hJ_mem_left n)
  · -- every element of `I` is fixed on the right by some `e n`
    intro x hx
    have hstab : ∀ (y : R) (n : ℕ), y * e n = y → ∀ m, n ≤ m → y * e m = y := by
      intro y n hy m hnm
      calc y * e m = y * e n * e m := by rw [hy]
        _ = y * (e n * e m) := by rw [mul_assoc]
        _ = y := by rw [hmono n m hnm, hy]
    let S : Submodule R R :=
      { carrier := {y : R | ∃ n, y * e n = y}
        add_mem' := by
          rintro y z ⟨n, hn⟩ ⟨m, hm⟩
          exact ⟨max n m, by
            rw [add_mul, hstab y n hn _ (le_max_left n m), hstab z m hm _ (le_max_right n m)]⟩
        zero_mem' := ⟨0, by rw [zero_mul]⟩
        smul_mem' := by
          rintro r y ⟨n, hn⟩
          exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn]⟩ }
    have hsub : I ≤ S := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      exact ⟨n, (hinv n).2.2 n le_rfl⟩
    exact hsub hx

/-- **Kaplansky's Lemma 1**, in the `IsCountablyGenerated` packaging. -/
theorem projective_of_isCountablyGenerated_of_vonNeumannRegular
    (hreg : IsVonNeumannRegular R) (I : Ideal R) (hI : IsCountablyGenerated R I) :
    Module.Projective R I := by
  classical
  obtain ⟨s, hs, hspan⟩ := (isCountablyGenerated_submodule_iff I).mp hI
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine projective_of_span_range_of_vonNeumannRegular hreg I (fun _ => 0) (fun _ => I.zero_mem)
      ?_
    rw [← hspan]
    simp
  · obtain ⟨f, hf⟩ := hs.exists_eq_range hne
    refine projective_of_span_range_of_vonNeumannRegular hreg I f (fun n => ?_) (by rw [← hf, hspan])
    have : f n ∈ s := by rw [hf]; exact ⟨n, rfl⟩
    rw [← hspan]
    exact Submodule.subset_span this

/-- **Kaplansky's Lemmas 1 + 3 + 4 combined**: a von Neumann regular ring all of whose left ideals
are countably generated is left hereditary. -/
theorem forall_projective_of_vonNeumannRegular_of_countablyGeneratedSubmodules
    (hreg : IsVonNeumannRegular R) (hcg : CountablyGeneratedSubmodules R R) (I : Ideal R) :
    Module.Projective R I :=
  projective_of_isCountablyGenerated_of_vonNeumannRegular hreg I
    ((isCountablyGenerated_submodule_iff I).mpr (hcg I))

/-! ## The right-handed form

`Ideal Aᵐᵒᵖ` is the lattice of right ideals of `A`, and `Submodule Aᵐᵒᵖ A` is the same lattice
presented on the underlying type of `A`; `opLinearEquiv` identifies them. -/

/-- `A`, as a right `A`-module, is `Aᵐᵒᵖ`-linearly isomorphic to `Aᵐᵒᵖ`. -/
def opLinearEquiv (A : Type u) [Ring A] : A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl

theorem isVonNeumannRegular_op {A : Type u} [Ring A] (h : IsVonNeumannRegular A) :
    IsVonNeumannRegular Aᵐᵒᵖ := by
  intro x
  obtain ⟨y, hy⟩ := h x.unop
  refine ⟨MulOpposite.op y, ?_⟩
  apply MulOpposite.unop_injective
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op]
  rw [← mul_assoc]
  exact hy

/-- **Kaplansky's Lemma 1, right-handed.**  A von Neumann regular ring all of whose *right* ideals
are countably generated is right hereditary. -/
theorem forall_ideal_projective_op {A : Type u} [Ring A] (hreg : IsVonNeumannRegular A)
    (hcg : CountablyGeneratedSubmodules Aᵐᵒᵖ A) (I : Ideal Aᵐᵒᵖ) :
    Module.Projective Aᵐᵒᵖ I :=
  forall_projective_of_vonNeumannRegular_of_countablyGeneratedSubmodules
    (isVonNeumannRegular_op hreg)
    (hcg.of_surjective (opLinearEquiv A).toLinearMap (opLinearEquiv A).surjective) I

end DartLean
