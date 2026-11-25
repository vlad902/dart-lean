module

public import DartLean.Slop.Injectivity.FIInjectiveIZero
public import DartLean.Slop.Injectivity.FIInjectiveSocle
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_107.Def

@[expose] public section

universe u

namespace DartLean

/-! # The ACCP tower: P-injective rings with ACC on principal ideals are `I₀` once seeded

Shared engine of `T_101158` and `T_101160`.  Left-handed throughout: `Ideal S` is
the lattice of left ideals, `P_95.left S` is left P-injectivity and `P_88.left S` is ACC on
principal left ideals.

Fix `a ∉ J`, `b ≠ 0` with `S b ∩ l(a) = 0`, and `K ⊇ l(a)` maximal with `K ∩ S b = 0`.  Call `v`
*seeded* if `K v = 0` and `b v = b`.
* For seeded `v`, `l(v²) = K` by maximality, so `l(v²) ⊆ l(v)` and left P-injectivity gives
  `v = v² y` (`exists_mul_sq_eq`).  Then `v⁺ = v y` is seeded and `v v⁺ = v`.
* Iterating, `S v₀ ⊆ S v₁ ⊆ ⋯`; ACCP stops it, `vₙ₊₁ = r vₙ`, and `vₙ₊₁² = r vₙ vₙ₊₁ = vₙ₊₁`
  (`exists_idem_of_seed`).
* The idempotent `e` is seeded, so `l(a) ⊆ K ⊆ l(e)` puts `e ∈ a S`, and `b e = b ≠ 0`.
So every `a ∉ J` has a nonzero idempotent in `a S`, and `S` is `I₀` (`p48_of_seed`).

A seed exists when the projection `K ⊕ S b → S b` extends to a right multiplication: by
FI-injectivity always (`p48_of_P_108`), by simple-injectivity when `S b` is simple, which an
essential left socle allows (`p48_of_P_107`).
-/

namespace FIACCP

variable {S : Type u} [Ring S]

/-- **The tower step.**  If `K` is maximal with `K ∩ L = 0`, `K v = 0` and `v` fixes `L`
(`x v = x` for `x ∈ L`), then `l(v²) = K ⊆ l(v)` and left P-injectivity gives `v = v² y`. -/
theorem exists_mul_sq_eq (hpi : P_95.left S) {L K : Ideal S} {v : S}
    (hmax : Maximal (fun K' : Ideal S => Disjoint L K') K)
    (hKv : ∀ k ∈ K, k * v = 0) (hLv : ∀ x ∈ L, x * v = x) : ∃ y, v * v * y = v := by
  have hle : ∀ y, y * (v * v) = 0 → y ∈ K := by
    intro y hy
    have hdisj : Disjoint L (leftAnnihilator {v * v}) := by
      rw [Submodule.disjoint_def]
      intro z hz hz2
      have h1 := mem_leftAnnihilator_singleton.mp hz2
      rwa [← mul_assoc, hLv z hz, hLv z hz] at h1
    have hK : K ≤ leftAnnihilator {v * v} := fun k hk =>
      mem_leftAnnihilator_singleton.mpr (by rw [← mul_assoc, hKv k hk, zero_mul])
    exact hmax.2 hdisj hK (mem_leftAnnihilator_singleton.mpr hy)
  obtain ⟨y, hy⟩ := (P_95_iff S).mp hpi (v * v) v fun x hx => hKv x (hle x hx)
  exact ⟨y, hy.symm⟩

/-- **The tower stabilises.**  With ACC on principal left ideals, a seeded `v₀` yields a seeded
idempotent. -/
theorem exists_idem_of_seed (hpi : P_95.left S) (hacc : P_88.left S) {b v₀ : S} {K : Ideal S}
    (hmax : Maximal (fun K' : Ideal S => Disjoint (Ideal.span {b}) K') K)
    (hKv₀ : ∀ k ∈ K, k * v₀ = 0) (hbv₀ : b * v₀ = b) :
    ∃ e : S, IsIdempotentElem e ∧ (∀ k ∈ K, k * e = 0) ∧ b * e = b := by
  let T := {v : S // (∀ k ∈ K, k * v = 0) ∧ b * v = b}
  have step : ∀ v : T, ∃ w : T, v.val * w.val = v.val := by
    rintro ⟨v, hKv, hbv⟩
    obtain ⟨y, hy⟩ := exists_mul_sq_eq hpi hmax hKv fun x hx => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [mul_assoc, hbv]
    refine ⟨⟨v * y, fun k hk => by rw [← mul_assoc, hKv k hk, zero_mul], ?_⟩, ?_⟩
    · calc b * (v * y) = b * v * (v * y) := by rw [hbv]
        _ = b * (v * v * y) := by simp only [mul_assoc]
        _ = b := by rw [hy, hbv]
    · change v * (v * y) = v
      rw [← mul_assoc, hy]
  choose g hg using step
  let seq : ℕ → T := fun n => g^[n] ⟨v₀, hKv₀, hbv₀⟩
  have hseq : ∀ n, seq (n + 1) = g (seq n) := fun n =>
    Function.iterate_succ_apply' g n _
  have : WellFoundedGT {I : Ideal S // I.IsPrincipal} := hacc
  let c : ℕ →o {I : Ideal S // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {(seq n).val}, ⟨⟨(seq n).val, rfl⟩⟩⟩,
      monotone_nat_of_le_succ fun n => by
        change Ideal.span {(seq n).val} ≤ Ideal.span {(seq (n + 1)).val}
        rw [Ideal.span_singleton_le_iff_mem, hseq, ← hg (seq n)]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition c
  have heq : Ideal.span {(seq N).val} = Ideal.span {(seq (N + 1)).val} :=
    congrArg Subtype.val (hN (N + 1) (Nat.le_succ N))
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (heq ▸ Ideal.mem_span_singleton_self (seq (N + 1)).val : (seq (N + 1)).val ∈ Ideal.span {(seq N).val})
  refine ⟨(seq (N + 1)).val, ?_, (seq (N + 1)).property.1, (seq (N + 1)).property.2⟩
  change (seq (N + 1)).val * (seq (N + 1)).val = (seq (N + 1)).val
  calc (seq (N + 1)).val * (seq (N + 1)).val = r * (seq N).val * (g (seq N)).val := by rw [hr, ← hseq]
    _ = r * (seq N).val := by rw [mul_assoc, hg]
    _ = (seq (N + 1)).val := hr

/-- **Seeded `I₀`.**  In a left P-injective ring with ACC on principal left ideals, suppose every
`a ∉ J` has some `b ≠ 0` with `S b ∩ l(a) = 0` such that, for every `K` maximal with
`K ∩ S b = 0`, the projection `K ⊕ S b → S b` is a right multiplication.  Then `S` is `I₀`. -/
theorem p48_of_seed (hpi : P_95.left S) (hacc : P_88.left S)
    (hseed : ∀ a : S, a ∉ Ring.jacobson S → ∃ b : S, b ≠ 0 ∧
      Disjoint (Ideal.span {b}) (leftAnnihilator {a}) ∧
      ∀ K : Ideal S, Maximal (fun K' : Ideal S => Disjoint (Ideal.span {b}) K') K →
        ∃ v : S, (∀ k ∈ K, k * v = 0) ∧ b * v = b) : P_48 S := by
  refine FIIZero.p48_of_forall fun a ha => ?_
  obtain ⟨b, hb0, hdisj, hv⟩ := hseed a ha
  obtain ⟨K, hlK, hmax⟩ := exists_maximal_disjoint_of_le hdisj
  obtain ⟨v₀, hKv₀, hbv₀⟩ := hv K hmax
  obtain ⟨e, he, hKe, hbe⟩ := exists_idem_of_seed hpi hacc hmax hKv₀ hbv₀
  obtain ⟨s, hs⟩ := (P_95_iff S).mp hpi a e fun x hx =>
    hKe x (hlK (mem_leftAnnihilator_singleton.mpr hx))
  exact ⟨e, he, ⟨s, hs⟩, fun h0 => hb0 (by rw [← hbe, h0, mul_zero])⟩

/-- In a left P-injective ring every `a ∉ J` has `b ≠ 0` with `S b ∩ l(a) = 0` (`J = Z_l`). -/
theorem exists_disjoint_of_not_mem (hpi : P_95.left S) {a : S} (ha : a ∉ Ring.jacobson S) :
    ∃ b : S, b ≠ 0 ∧ Disjoint (Ideal.span {b}) (leftAnnihilator {a}) := by
  have hness : ¬ IsEssential (leftAnnihilator {a}) := fun h =>
    ha (mem_jacobson_of_isEssential_leftAnnihilator_pInjective hpi h)
  simp only [IsEssential, not_forall] at hness
  obtain ⟨X, hX, hXa⟩ := hness
  rw [not_not] at hXa
  obtain ⟨b, hbX, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX
  refine ⟨b, hb0, Disjoint.mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hbX) ?_⟩
  rw [disjoint_iff, inf_comm, hXa]

/-- **T_101158, left-handed**: left FI-injective ∧ ACC on principal left ideals ⟹
`I₀`.  FI is used once, to seed the tower. -/
theorem p48_of_P_108 (hL : P_108.left S) (hacc : P_88.left S) : P_48 S := by
  have hpi := T_160 hL
  refine p48_of_seed hpi hacc fun a ha => ?_
  obtain ⟨b, hb0, hdisj⟩ := exists_disjoint_of_not_mem hpi ha
  refine ⟨b, hb0, hdisj, fun K hmax => ?_⟩
  obtain ⟨v, hKv, hv⟩ :=
    FIInjective.exists_mul_of_disjoint hL hmax.1.symm (Submodule.fg_span_singleton b)
  exact ⟨v, hKv, hv b (Ideal.mem_span_singleton_self b)⟩

/-- A nonzero element of a minimal left ideal generates a simple left ideal. -/
theorem isSimpleModule_span_of_isMinElem {q : S} (hq : FISocle.IsMinElem q) (hq0 : q ≠ 0) :
    IsSimpleModule S (Ideal.span {q}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨by rwa [Ne, Ideal.span_singleton_eq_bot], fun N hN => ?_⟩
  by_contra hN0
  obtain ⟨z, hzN, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp (hN.le hzN)
  obtain ⟨u, hu⟩ := hq r hz0
  refine hN.ne (le_antisymm hN.le ?_)
  rw [Ideal.span_singleton_le_iff_mem, ← hu]
  exact N.smul_mem u hzN

/-- **T_101160, left-handed**: left simple-injective ∧ left P-injective ∧ ACC on
principal left ideals ∧ essential left socle ⟹ `I₀`.  The seed comes from a minimal left ideal
`S q` with `q a ≠ 0`, where simple-injectivity replaces FI. -/
theorem p48_of_P_107 (hsi : P_107.left S) (hpi : P_95.left S) (hacc : P_88.left S)
    (hS : P_101.left S) : P_48 S := by
  refine p48_of_seed hpi hacc fun a ha => ?_
  obtain ⟨q, hq, hqa⟩ := FISocle.exists_minElem_mul_ne_zero_of_P_95 hpi hS ha
  have hq0 : q ≠ 0 := fun h => hqa (by rw [h, zero_mul])
  refine ⟨q, hq0, ?_, fun K hmax => ?_⟩
  · rw [Submodule.disjoint_def]
    intro z hz hza
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    by_contra hrq
    obtain ⟨u, hu⟩ := hq r hrq
    exact hqa (by rw [← hu, mul_assoc, mem_leftAnnihilator_singleton.mp hza, mul_zero])
  · have hsimple := isSimpleModule_span_of_isMinElem hq hq0
    obtain ⟨v, hKv, hv⟩ := FIInjective.exists_mul_of_disjoint_of_extends hmax.1.symm
      fun T f hf => hsi T f (by rw [hf]; exact hsimple)
    exact ⟨v, hKv, hv q (Ideal.mem_span_singleton_self q)⟩

end FIACCP

end DartLean
