module

public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular
public import DartLean.Slop.RingProperties.P_97.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101156` — right P-injective ∧ right Kasch ∧ left linearly compact ∧ right semi-Noetherian
⟹ right T-nilpotent radical

**Proof** ("coset threading"), written here in the mirrored
(left) form `LCThread.p97_left`.  Suppose `f₀, f₁, … ∈ J` with every `aₙ = f₀ ⋯ fₙ ≠ 0`, and put
`cₙ = fₙ₊₁`, so `aₙ₊₁ = aₙ cₙ`.
1. `U = ⋃ l(aₙ)` is a proper left ideal; a maximal `T ⊇ U` has `r(T) ∋ s ≠ 0` (left Kasch), so
   `l(aₙ) ⊆ l(s)` and left P-injectivity gives `s ∈ aₙ R` for every `n`.
2. *Threading* (`LCThread.exists_thread`, right linear compactness): the sets
   `Cₙ = {y : aₙ y = s}` are nonempty cosets of right ideals with `cₙ Cₙ₊₁ ⊆ Cₙ`; linear
   compactness yields `yₙ ∈ Cₙ` with `yₙ = cₙ yₙ₊₁`.
3. *Semi-Noetherian radical step* (left semi-Noetherian): `I = Σ R yₙ` satisfies `I = J I`, so it has no maximal
   submodule (`SemiNoetherianRadical.smul_mem_of_maximal`); hence `I = 0`, but `aₙ yₙ = s ≠ 0`.

Citation: none found; the rule combines Nicholson–Yousif's
annihilator characterisation of P-injectivity (W. K. Nicholson, M. F. Yousif, *Quasi-Frobenius
Rings*, CUP 2003, Lemma 5.1) with a threading argument that is this formalization's own.
-/

namespace LCThread

open MulOpposite

variable {R : Type u} [Ring R]

/-- `x` lies in the image `{y q | y a = s}`. -/
def InIm (a s q x : R) : Prop := ∃ y, y * a = s ∧ y * q = x

/-- The left ideal `{z q | z a = 0}`. -/
def imIdeal (a q : R) : Ideal R :=
  (LinearMap.ker (LinearMap.mulRight R a)).map (LinearMap.mulRight R q)

theorem inIm_iff {a s q d : R} (hd : d * a = s) {x : R} :
    InIm a s q x ↔ x - d * q ∈ imIdeal a q := by
  simp only [InIm, imIdeal, Submodule.mem_map, LinearMap.mem_ker, LinearMap.mulRight_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y - d, by rw [sub_mul, hy, hd, sub_self], by rw [sub_mul]⟩
  · rintro ⟨z, hz, hzx⟩
    refine ⟨z + d, by rw [add_mul, hz, hd, zero_add], ?_⟩
    rw [add_mul, hzx, sub_add_cancel]

/-- **The linear-compactness step**: a coset `E` meeting every member of a decreasing chain of
cosets `Aₖ` meets their intersection. -/
theorem exists_inIm_chain (h : IsLinearlyCompact R R) (a s q : ℕ → R) (a₀ s₀ q₀ : R)
    (hanti : ∀ k x, InIm (a (k + 1)) (s (k + 1)) (q (k + 1)) x → InIm (a k) (s k) (q k) x)
    (hne : ∀ k, ∃ x, InIm a₀ s₀ q₀ x ∧ InIm (a k) (s k) (q k) x) :
    ∃ x, InIm a₀ s₀ q₀ x ∧ ∀ k, InIm (a k) (s k) (q k) x := by
  classical
  have hle : ∀ k K, k ≤ K → ∀ x, InIm (a K) (s K) (q K) x → InIm (a k) (s k) (q k) x := by
    intro k K hkK
    induction K, hkK using Nat.le_induction with
    | base => exact fun _ h => h
    | succ K _ ih => exact fun x hx => ih x (hanti K x hx)
  choose x hx0 hxk using hne
  choose d₀ hd₀ using fun _ : Unit => (hx0 0)
  have hd : ∀ k, ∃ d, d * a k = s k := fun k => by
    obtain ⟨y, hy, -⟩ := hxk k; exact ⟨y, hy⟩
  choose d hd using hd
  obtain ⟨y₀, hy₀, -⟩ := hx0 0
  let N : Option ℕ → Submodule R R := fun o => match o with
    | none => imIdeal a₀ q₀
    | some k => imIdeal (a k) (q k)
  let c : Option ℕ → R := fun o => match o with
    | none => y₀ * q₀
    | some k => d k * q k
  obtain ⟨z, hz⟩ := h.system N c fun S => by
    refine ⟨x (S.sup fun o => o.getD 0), fun o ho => ?_⟩
    cases o with
    | none => exact (inIm_iff hy₀).1 (hx0 _)
    | some k =>
      exact (inIm_iff (hd k)).1 (hle k _ (Finset.le_sup (f := fun o => o.getD 0) ho) _ (hxk _))
  exact ⟨z, (inIm_iff hy₀).2 (hz none), fun k => (inIm_iff (hd k)).2 (hz (some k))⟩

/-- **Coset threading.**  In a left linearly compact ring, if `aₙ₊₁ = cₙ aₙ` and `s ∈ R aₙ` for
all `n`, there are `yₙ` with `yₙ aₙ = s` and `yₙ₊₁ cₙ = yₙ`. -/
theorem exists_thread (h : P_170.left R) (a c : ℕ → R) (s : R)
    (ha : ∀ n, a (n + 1) = c n * a n) (hs : ∀ n, ∃ d, d * a n = s) :
    ∃ y : ℕ → R, ∀ n, y n * a n = s ∧ y (n + 1) * c n = y n := by
  have hLC : IsLinearlyCompact R R := h
  -- `q n k = c (n + k - 1) ⋯ c n`
  let q : ℕ → ℕ → R := fun n k => Nat.rec 1 (fun k qk => c (n + k) * qk) k
  have hq0 : ∀ n, q n 0 = 1 := fun _ => rfl
  have hqs : ∀ n k, q n (k + 1) = c (n + k) * q n k := fun _ _ => rfl
  have hqc : ∀ n k, q n (k + 1) = q (n + 1) k * c n := by
    intro n k
    induction k with
    | zero => simp [hqs, hq0]
    | succ k ih =>
      rw [hqs, ih, hqs, ← mul_assoc, show n + (k + 1) = n + 1 + k by omega]
  let K : ℕ → R → Prop := fun n x => ∀ k, InIm (a (n + k)) s (q n k) x
  have hanti : ∀ n k x, InIm (a (n + (k + 1))) s (q n (k + 1)) x → InIm (a (n + k)) s (q n k) x := by
    rintro n k x ⟨y, hy, rfl⟩
    refine ⟨y * c (n + k), ?_, ?_⟩
    · rw [mul_assoc, ← ha, ← hy]; rfl
    · rw [hqs, mul_assoc]
  -- the first element
  have hK0 : ∃ x, K 0 x := by
    obtain ⟨x, -, hx⟩ := exists_inIm_chain hLC (fun k => a (0 + k)) (fun _ => s) (q 0)
      0 0 1 (fun k x hx => hanti 0 k x hx) fun k => by
        obtain ⟨d, hd⟩ := hs (0 + k)
        exact ⟨d * q 0 k, ⟨d * q 0 k, by simp, by simp⟩, ⟨d, hd, rfl⟩⟩
    exact ⟨x, hx⟩
  -- the step
  have hstep : ∀ n x, K n x → ∃ x', K (n + 1) x' ∧ x' * c n = x := by
    intro n x hx
    obtain ⟨x', hx'1, hx'2⟩ := exists_inIm_chain hLC (fun k => a (n + 1 + k)) (fun _ => s)
      (q (n + 1)) (c n) x 1 (fun k x hx => hanti (n + 1) k x hx) fun k => by
        obtain ⟨y, hy, hyx⟩ := hx (k + 1)
        refine ⟨y * q (n + 1) k, ⟨y * q (n + 1) k, ?_, mul_one _⟩, ⟨y, ?_, rfl⟩⟩
        · rw [mul_assoc, ← hqc, hyx]
        · rw [show n + 1 + k = n + (k + 1) by omega, hy]
    obtain ⟨y, hy, hy1⟩ := hx'1
    rw [mul_one] at hy1
    exact ⟨x', hx'2, hy1 ▸ hy⟩
  choose x₀ hx₀ using hK0
  choose g hg hgc using hstep
  let seq : (n : ℕ) → {x // K n x} := fun n =>
    Nat.rec ⟨x₀, hx₀⟩ (fun n p => ⟨g n p.val p.property, hg n p.val p.property⟩) n
  refine ⟨fun n => (seq n).val, fun n => ⟨?_, hgc n _ (seq n).property⟩⟩
  obtain ⟨y, hy, hyx⟩ := (seq n).property 0
  rw [hq0, mul_one] at hyx
  change (seq n).val * a n = s
  rw [← hyx]
  simpa using hy

/-- **T_101156, mirrored (left) form**: left P-injective ∧ left Kasch ∧ right linearly compact ∧ left
semi-Noetherian ⟹ left T-nilpotent radical. -/
theorem p97_left (h95 : P_95.left R) (h81 : P_81.left R) (h170 : P_170.right R)
    (h176 : P_176.left R) : P_97.left R := by
  intro f hf
  by_contra! hne
  let a : ℕ → R := fun n => (List.ofFn fun i : Fin (n + 1) => f i).prod
  have ha : ∀ n, a (n + 1) = a n * f (n + 1) := by
    intro n
    simp only [a, List.ofFn_succ', List.prod_concat]
    rfl
  have hmono : ∀ {x : R} {n m : ℕ}, n ≤ m → x * a n = 0 → x * a m = 0 := by
    intro x n m hnm hx
    induction m, hnm using Nat.le_induction with
    | base => exact hx
    | succ m _ ih => rw [ha, ← mul_assoc, ih, zero_mul]
  let U : Ideal R :=
    { carrier := {x | ∃ n, x * a n = 0}
      zero_mem' := ⟨0, zero_mul _⟩
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨max n m, ?_⟩
        rw [add_mul, hmono (le_max_left n m) hn, hmono (le_max_right n m) hm, add_zero]
      smul_mem' := by
        rintro r x ⟨n, hn⟩
        exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩ }
  have hU : U ≠ ⊤ := by
    intro h
    obtain ⟨n, hn⟩ : (1 : R) ∈ U := h ▸ Submodule.mem_top
    exact hne n (by rw [one_mul] at hn; exact hn)
  obtain ⟨T, hT, hUT⟩ := Ideal.exists_le_maximal U hU
  obtain ⟨s, hs0, hsT⟩ := KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hT
  have hsa : ∀ n, ∃ d, s = a n * d := fun n =>
    (P_95_iff R).1 h95 (a n) s fun x hx => hsT x (hUT ⟨n, hx⟩)
  -- threading in `Rᵐᵒᵖ`
  obtain ⟨z, hz⟩ := exists_thread (R := Rᵐᵒᵖ) h170 (fun n => op (a n)) (fun n => op (f (n + 1)))
    (op s) (fun n => by rw [ha, op_mul]) fun n => by
      obtain ⟨d, hd⟩ := hsa n
      exact ⟨op d, by rw [hd, op_mul]⟩
  let w : ℕ → R := fun n => (z n).unop
  have hw1 : ∀ n, a n * w n = s := fun n => by
    simpa [w] using congrArg unop (hz n).1
  have hw2 : ∀ n, f (n + 1) * w (n + 1) = w n := fun n => by
    simpa [w] using congrArg unop (hz n).2
  -- semi-Noetherian radical step
  let I : Ideal R := Ideal.span (Set.range w)
  have hI : I ≠ ⊥ := by
    intro h
    have : w 0 ∈ I := Ideal.subset_span ⟨0, rfl⟩
    rw [h, Ideal.mem_bot] at this
    exact hs0 (by rw [← hw1 0, this, mul_zero])
  obtain ⟨M, hMI, hMne, hmax⟩ := h176 I hI
  refine hMne (le_antisymm hMI (Ideal.span_le.2 ?_))
  rintro _ ⟨n, rfl⟩
  rw [← hw2 n]
  exact SemiNoetherianRadical.smul_mem_of_maximal hMI hmax (hf (n + 1))
    (Ideal.subset_span ⟨n + 1, rfl⟩)

end LCThread

variable {R : Type u} [Ring R]

/-- **T_101156** (DaRT sides `3:95 ∧ 3:81 ∧ 2:170 ∧ 3:176 ⟹ 3:97`): *a right P-injective, right
Kasch, left linearly compact, right semi-Noetherian ring has right T-nilpotent Jacobson radical.* -/
@[dart_ring_theorem]
theorem T_101156 : P_95.right R ∧ P_81.right R ∧ P_170.left R ∧ P_176.right R → P_97.right R :=
  fun ⟨h95, h81, h170, h176⟩ =>
    LCThread.p97_left (R := Rᵐᵒᵖ) h95 h81 ((RingProperty.left_iff_right_op R).1 h170) h176

/-- The mirror of **T_101156**: *left P-injective ∧ left Kasch ∧ right linearly compact ∧ left
semi-Noetherian ⟹ left T-nilpotent radical.* -/
theorem T_101156_mirror :
    P_95.left R ∧ P_81.left R ∧ P_170.right R ∧ P_176.left R → P_97.left R :=
  fun ⟨h95, h81, h170, h176⟩ => LCThread.p97_left h95 h81 h170 h176

end DartLean
