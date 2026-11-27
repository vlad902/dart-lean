module

public import DartLean.Slop.Distributive.SymmetricDistributiveACCP
public import DartLean.Slop.RingTheorems.T_100
public import DartLean.Slop.RingTheorems.T_100559
public import DartLean.Slop.RingTheorems.T_221
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingProperties.P_66.Meta
public import DartLean.Slop.RingProperties.P_104.Meta

@[expose] public section

universe u

namespace DartLean

/-! # Semilocal left distributive rings with right ACCP are left principal ideal rings

Engine of `T_101329`.  `A` is **semilocal** (`P_24`), **left distributive** (`P_104.left`) and
has **ACC on principal right ideals** (`P_88.right`).  Then `A` has finitely many maximal left
ideals, each two-sided and completely prime (`DistributiveUniformDim.isCP_of_isMaximal`), all
idempotents are central, and `A` is left Bézout (`T_100`, `T_100559_left`).  "cp" means completely prime
two-sided ideal.

* `exists_back`: right ACCP stops any chain `x = y m` (`y` again of the same kind) at a step
  where also `y = x u`.
* `eq_zero_or_eq_zero_of_isUnit` (**zero-product lemma**): if `ab = 0` and `t = a + b` is a unit,
  then `e = t⁻¹ b` is an idempotent with `a e = 0` and `b = t e`; in an indecomposable ring one of
  `a, b` is `0`.
* *Indecomposable, nonlocal* `A`, maximal left ideal `M`:
  - `exists_pi`: some `π ∈ M` outside every other maximal left ideal is not a product `y m` with
    `y, m ∈ M` (else a maximal principal right ideal `xA` gives `x (1 - u m) = 0` with
    complementary residues);
  - `eq_mul_of_mem`: `M = A π` (left Bézout on `A π + A y`);
  - `pow_ne_mul_pow_succ`: `πⁿ ∉ A πⁿ⁺¹` (zero-product lemma on `(1 - c π) πⁿ = 0`);
  - `isCP_pow`: `Q_M = ⋂ A πⁿ` is a cp ideal strictly inside `M` (orders are additive: units modulo
    `M` move past powers of `π`).
* `eq_zero_of_forall_isMinCP`: no minimal cp ideal is maximal, so some `t ∈ J(A)` avoids all of
  them (prime avoidance); Stephenson's criterion writes every `z` of their intersection `C` as
  `r t` with `r ∈ C`, and right ACCP gives `z = 0`.  `noZeroDivisors_of`: lifting idempotents
  (`SymDistACCP.exists_decomposition`) and indecomposability leave a single minimal cp ideal,
  which is `0`: `A` is a domain.
* Domain: `⋂ A πⁿ = 0` (`eq_zero_of_forall_pow`), so every nonzero `x` has a finite order at each
  maximal ideal; the sum of the orders strictly drops along a strictly ascending chain of principal
  left ideals (`P_88_left_of_ord`).  Left Bézout with left ACCP is left PIR (`T_221`).
* `P_66_left`: induction on the number of maximal left ideals, splitting off central idempotents;
  local factors are left chain rings, left PIR by `T_100813`.

Source: no published source is known for the main results; built on Tuganbaev, *Semidistributive
Modules and Rings* (Kluwer, 1998), §§1.2, 3.47, 5.2, 7.13, 9.4.
-/

namespace SemilocalDistACCP

open DistributiveUniformDim SymDistACCP

variable {A : Type u} [Ring A]

/-! ### Generic facts -/

/-- **Back-chains stop.**  If every `x` with `p x` factors as `y m` with `p y` and `q m`, right
ACCP gives such a factorization `x = y m` with moreover `y = x u`. -/
theorem exists_back (h88 : P_88.right A) {p q : A → Prop}
    (hstep : ∀ x, p x → ∃ y m, p y ∧ q m ∧ x = y * m) {x₀ : A} (h0 : p x₀) :
    ∃ x y m u, p x ∧ p y ∧ q m ∧ x = y * m ∧ y = x * u := by
  choose! g mm hg hq hgm using hstep
  let s : ℕ → A := fun n => g^[n] x₀
  have hsucc : ∀ n, s (n + 1) = g (s n) := fun n => by
    simp only [s, Function.iterate_succ_apply']
  have hs : ∀ n, p (s n) := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hsucc]; exact hg _ ih
  obtain ⟨k, c, hc⟩ : ∃ k c, s (k + 1) = s k * c := by
    by_contra hcon
    push Not at hcon
    exact ReversibleDistributiveACCP.not_exists_strict_chain h88
      ⟨s, fun k => ⟨⟨mm (s k), by rw [hsucc]; exact hgm _ (hs k)⟩, fun ⟨c, hc⟩ => hcon k c hc⟩⟩
  exact ⟨s k, s (k + 1), mm (s k), c, hs k, hs (k + 1), hq _ (hs k),
    by rw [hsucc]; exact hgm _ (hs k), hc⟩

/-- An element in no maximal left ideal of a left distributive ring is a unit. -/
theorem isUnit_of_forall_notMem (hd : P_104.left A) {x : A}
    (hx : ∀ M : Ideal A, M.IsMaximal → x ∉ M) : IsUnit x := by
  obtain ⟨u, hu⟩ := exists_mul_eq_one_of_forall_notMem hx
  obtain ⟨w, hw⟩ := exists_mul_eq_one_of_forall_notMem (x := u) fun M hM hmem =>
    hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hu ▸ mul_mem_of_isMaximal hd hM hmem _))
  have hwx : w = x := by
    calc w = w * (u * x) := by rw [hu, mul_one]
      _ = x := by rw [← mul_assoc, hw, one_mul]
  exact ⟨⟨x, u, hwx ▸ hw, hu⟩, rfl⟩

/-- **Zero-product lemma.**  In an indecomposable ring with right ACCP, `ab = 0` with `a + b` a
unit forces `a = 0` or `b = 0`. -/
theorem eq_zero_or_eq_zero_of_isUnit (h88 : P_88.right A)
    (hind : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) {a b : A} (hab : a * b = 0)
    (ht : IsUnit (a + b)) : a = 0 ∨ b = 0 := by
  obtain ⟨t, ht⟩ := ht
  set s : A := ↑t⁻¹ with hs
  have hst : s * (a + b) = 1 := by rw [← ht]; exact t.inv_mul
  have hts : (a + b) * s = 1 := by rw [← ht]; exact t.mul_inv
  have hcomm : Commute (a + b) s := hts.trans hst.symm
  have hb : b = s * b * b := by
    calc b = s * ((a + b) * b) := by rw [← mul_assoc, hst, one_mul]
      _ = s * b * b := by rw [add_mul, hab, zero_add, mul_assoc]
  obtain ⟨k, c, hc⟩ : ∃ k c, s ^ (k + 1) * b = s ^ k * b * c := by
    by_contra hcon
    push Not at hcon
    refine ReversibleDistributiveACCP.not_exists_strict_chain h88
      ⟨fun n => s ^ n * b, fun n => ⟨⟨b, ?_⟩, fun ⟨c, hc⟩ => hcon n c hc⟩⟩
    change s ^ n * b = s ^ (n + 1) * b * b
    rw [pow_succ, mul_assoc (s ^ n) s, mul_assoc (s ^ n), ← hb]
  -- multiply by `(a + b)ᵏ`: `s b = b c`
  have hpow : (a + b) ^ k * s ^ k = 1 := by rw [← hcomm.mul_pow, hts, one_pow]
  have hsb : s * b = b * c := by
    calc s * b = (a + b) ^ k * s ^ k * (s * b) := by rw [hpow, one_mul]
      _ = (a + b) ^ k * (s ^ (k + 1) * b) := by rw [pow_succ]; noncomm_ring
      _ = (a + b) ^ k * s ^ k * (b * c) := by rw [hc]; noncomm_ring
      _ = b * c := by rw [hpow, one_mul]
  set e := s * b with he
  have hae : a * e = 0 := by rw [hsb, ← mul_assoc, hab, zero_mul]
  have hbe : b = (a + b) * e := by rw [he, ← mul_assoc, hts, one_mul]
  have hidem : IsIdempotentElem e := by
    have hbe' : b * e = (a + b) * e := by rw [add_mul, hae, zero_add]
    change e * e = e
    calc e * e = s * (b * e) := by rw [he, mul_assoc]
      _ = e := by rw [hbe', ← mul_assoc, hst, one_mul]
  rcases hind e hidem with h | h
  · right; rw [hbe, h, mul_zero]
  · left; rw [← mul_one a, ← h, hae]

/-- The zero-product lemma with the unit test: `a + b` lying in no maximal left ideal. -/
theorem eq_zero_or_eq_zero (hd : P_104.left A) (h88 : P_88.right A)
    (hind : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) {a b : A} (hab : a * b = 0)
    (ht : ∀ M : Ideal A, M.IsMaximal → a + b ∉ M) : a = 0 ∨ b = 0 :=
  eq_zero_or_eq_zero_of_isUnit h88 hind hab (isUnit_of_forall_notMem hd ht)

/-! ### An indecomposable nonlocal ring: the maximal ideals are principal -/

section Pi

variable (hd : P_104.left A) (h88 : P_88.right A)
  (hind : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1)
  (hnl : ∀ M : Ideal A, M.IsMaximal → ∃ N : Ideal A, N.IsMaximal ∧ N ≠ M)
  (hfin : {M : Ideal A | M.IsMaximal}.Finite)
include hd h88 hind hnl hfin

/-- **`M ≠ M²`, with a good element.**  Some `π ∈ M` lies in no other maximal left ideal and is
not a product `y m` with `y, m ∈ M`. -/
theorem exists_pi {M : Ideal A} (hM : M.IsMaximal) :
    ∃ π ∈ M, (∀ N : Ideal A, N.IsMaximal → N ≠ M → π ∉ N) ∧
      ∀ y ∈ M, ∀ m ∈ M, π ≠ y * m := by
  classical
  obtain ⟨x₀, hx₀M, hx₀N⟩ := exists_forall_not_mem (I := (M : Set A)) M.zero_mem
    (fun x hx y hy => M.add_mem hx hy) (fun x hx y _ => mul_mem_of_isMaximal hd hM hx y)
    ((hfin.toFinset.erase M).image (fun N : Ideal A => (N : Set A)))
    (by
      intro P hP
      obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hP
      exact isCP_of_isMaximal hd ((Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hN)))
    (by
      intro P hP hsub
      obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨hNM, hN⟩ := Finset.mem_erase.mp hN
      have hN' : N.IsMaximal := (Set.Finite.mem_toFinset _).mp hN
      exact hNM (hM.eq_of_le hN'.ne_top hsub).symm)
  have hx₀N' : ∀ N : Ideal A, N.IsMaximal → N ≠ M → x₀ ∉ N := fun N hN hNM =>
    hx₀N _ (Finset.mem_image.mpr ⟨N, Finset.mem_erase.mpr ⟨hNM,
      (Set.Finite.mem_toFinset _).mpr hN⟩, rfl⟩)
  by_contra hcon
  push Not at hcon
  obtain ⟨x, y, m, u, ⟨hxM, hxN⟩, -, hm, hxy, hyx⟩ := exists_back h88
    (p := fun x => x ∈ M ∧ ∀ N : Ideal A, N.IsMaximal → N ≠ M → x ∉ N) (q := fun m => m ∈ M)
    (fun x ⟨hxM, hxN⟩ => by
      obtain ⟨y, hy, m, hm, rfl⟩ := hcon x hxM hxN
      exact ⟨y, m, ⟨hy, fun N hN hNM hyN => hxN N hN hNM (mul_mem_of_isMaximal hd hN hyN m)⟩,
        hm, rfl⟩) ⟨hx₀M, hx₀N'⟩
  have h0 : x * (1 - u * m) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hyx, ← hxy, sub_self]
  rcases eq_zero_or_eq_zero hd h88 hind h0 (fun N hN hmem => by
      by_cases hNM : N = M
      · subst hNM
        apply hN.ne_top
        rw [Ideal.eq_top_iff_one]
        have : (1 : A) = (x + (1 - u * m)) - x + u * m := by abel
        rw [this]
        exact N.add_mem (N.sub_mem hmem hxM) (N.mul_mem_left u hm)
      · have hb : 1 - u * m ∈ N :=
          ((isCP_of_isMaximal hd hN).mem_or_mem (h0 ▸ N.zero_mem)).resolve_left (hxN N hN hNM)
        exact hxN N hN hNM (by simpa using N.sub_mem hmem hb)) with h | h
  · obtain ⟨N, hN, hNM⟩ := hnl M hM
    exact hxN N hN hNM (h ▸ N.zero_mem)
  · apply hM.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : A) = (1 - u * m) + u * m := by abel
    rw [this, h, zero_add]
    exact M.mul_mem_left u hm

omit h88 hind hnl hfin in
/-- **`M = A π`** (left Bézout on `A π + A y`). -/
theorem eq_mul_of_mem (hb : P_67.left A) {M : Ideal A} (hM : M.IsMaximal) {π : A}
    (hπN : ∀ N : Ideal A, N.IsMaximal → N ≠ M → π ∉ N) (hπ2 : ∀ y ∈ M, ∀ m ∈ M, π ≠ y * m)
    (hπM : π ∈ M) {y : A} (hy : y ∈ M) : ∃ c, y = c * π := by
  classical
  have : IsBezout A := hb
  obtain ⟨d, hdspan'⟩ := (IsBezout.isPrincipal_of_FG (Ideal.span {π, y})
    ⟨{π, y}, by simp⟩).principal
  have hdspan : Ideal.span {π, y} = Ideal.span {d} := hdspan'
  have hdM : d ∈ M := by
    have : d ∈ Ideal.span {π, y} := hdspan ▸ Ideal.subset_span rfl
    exact (Ideal.span_le.mpr (by
      intro z hz
      rcases hz with rfl | rfl
      · exact hπM
      · exact hy)) this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp
    (show π ∈ Ideal.span {d} from hdspan ▸ Ideal.subset_span (by simp))
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.mp
    (show y ∈ Ideal.span {d} from hdspan ▸ Ideal.subset_span (by simp))
  have hcu : IsUnit c := isUnit_of_forall_notMem hd fun N hN hcN => by
    by_cases hNM : N = M
    · subst hNM; exact hπ2 c hcN d hdM hc.symm
    · exact hπN N hN hNM (hc ▸ mul_mem_of_isMaximal hd hN hcN d)
  obtain ⟨w, hw⟩ := hcu.exists_left_inv
  refine ⟨c' * w, ?_⟩
  rw [← hc', ← hc, mul_assoc, ← mul_assoc w, hw, one_mul]

end Pi

/-! ### Powers of `π` -/

section Pow

variable {M : Ideal A} {π : A}

/-- `π r = r' π`: `A π = M` is two-sided. -/
theorem exists_mul_eq (hd : P_104.left A) (hM : M.IsMaximal) (hπM : π ∈ M)
    (hgen : ∀ y ∈ M, ∃ c, y = c * π) (r : A) : ∃ r', π * r = r' * π :=
  hgen _ (mul_mem_of_isMaximal hd hM hπM r)

theorem exists_pow_mul_eq (hright : ∀ r : A, ∃ r', π * r = r' * π) :
    ∀ (n : ℕ) (r : A), ∃ r', π ^ n * r = r' * π ^ n
  | 0, r => ⟨r, by simp⟩
  | n + 1, r => by
    obtain ⟨r₁, h₁⟩ := exists_pow_mul_eq hright n r
    obtain ⟨r₂, h₂⟩ := hright r₁
    exact ⟨r₂, by rw [pow_succ', mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]⟩

/-- **Strict powers.**  `πⁿ ∉ A πⁿ⁺¹`. -/
theorem pow_ne_mul_pow_succ (hd : P_104.left A) (h88 : P_88.right A)
    (hind : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hnl : ∀ M : Ideal A, M.IsMaximal → ∃ N : Ideal A, N.IsMaximal ∧ N ≠ M)
    (hM : M.IsMaximal) (hπM : π ∈ M) (hπN : ∀ N : Ideal A, N.IsMaximal → N ≠ M → π ∉ N)
    (n : ℕ) (c : A) : π ^ n ≠ c * π ^ (n + 1) := by
  intro h
  have h1 : (1 - c * π) * π ^ n = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← pow_succ', ← h, sub_self]
  have hcπ : c * π ∈ M := M.mul_mem_left c hπM
  rcases n.eq_zero_or_pos with rfl | hn
  · apply hM.ne_top
    rw [Ideal.eq_top_iff_one]
    have : (1 : A) = c * π ^ (0 + 1) := by rw [← h, pow_zero]
    rw [this, zero_add, pow_one]; exact hcπ
  have hpowN : ∀ N : Ideal A, N.IsMaximal → N ≠ M → π ^ n ∉ N := fun N hN hNM hmem =>
    hπN N hN hNM ((isCP_of_isMaximal hd hN).mem_of_pow_mem n hmem)
  rcases eq_zero_or_eq_zero hd h88 hind h1 (fun N hN hmem => by
      by_cases hNM : N = M
      · subst hNM
        apply hN.ne_top
        rw [Ideal.eq_top_iff_one]
        have hpn : π ^ n ∈ N := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
          rw [zero_add, pow_succ]; exact N.mul_mem_left _ hπM
        have : (1 : A) = (1 - c * π + π ^ n) - π ^ n + c * π := by abel
        rw [this]
        exact N.add_mem (N.sub_mem hmem hpn) hcπ
      · have ha : 1 - c * π ∈ N :=
          ((isCP_of_isMaximal hd hN).mem_or_mem (h1 ▸ N.zero_mem)).resolve_right
            (hpowN N hN hNM)
        exact hpowN N hN hNM (by simpa using N.sub_mem hmem ha)) with h | h
  · apply hM.ne_top
    rw [Ideal.eq_top_iff_one]
    rw [sub_eq_zero] at h
    rw [h]; exact hcπ
  · obtain ⟨N, hN, hNM⟩ := hnl M hM
    exact hpowN N hN hNM (h ▸ N.zero_mem)

/-- A left inverse modulo a maximal left ideal. -/
theorem exists_one_sub_mul_mem (hM : M.IsMaximal) {v : A} (hv : v ∉ M) : ∃ a, 1 - a * v ∈ M := by
  have htop : M ⊔ Ideal.span {v} = ⊤ := by
    refine hM.out.2 _ (lt_of_le_of_ne le_sup_left fun h' => hv ?_)
    have : v ∈ M ⊔ Ideal.span {v} := Submodule.mem_sup_right (Ideal.subset_span rfl)
    rwa [← h'] at this
  obtain ⟨m, hm, z, hz, hmz⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨a, by rw [← hmz, add_sub_cancel_right]; exact hm⟩

/-- A right inverse modulo a maximal left ideal of a left distributive ring. -/
theorem exists_one_sub_mul_mem' (hd : P_104.left A) (hM : M.IsMaximal) {v : A} (hv : v ∉ M) :
    ∃ a, 1 - v * a ∈ M := by
  obtain ⟨a, ha⟩ := exists_one_sub_mul_mem hM hv
  have haM : a ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
    simpa using M.add_mem ha (mul_mem_of_isMaximal hd hM h v)))
  obtain ⟨b, hb⟩ := exists_one_sub_mul_mem hM haM
  refine ⟨a, ?_⟩
  have : 1 - v * a = (1 - b * a) + b * (1 - a * v) * a - (1 - b * a) * (v * a) := by noncomm_ring
  rw [this]
  exact M.sub_mem (M.add_mem hb (mul_mem_of_isMaximal hd hM (M.mul_mem_left b ha) a))
    (mul_mem_of_isMaximal hd hM hb _)

variable (hd : P_104.left A) (hM : M.IsMaximal) (hπM : π ∈ M)
  (hgen : ∀ y ∈ M, ∃ c, y = c * π) (hstrict : ∀ (n : ℕ) (c : A), π ^ n ≠ c * π ^ (n + 1))
include hd hM hπM hgen hstrict

omit hstrict in
/-- A product of two elements of `M` lies in `A π²`. -/
theorem exists_mul_eq_sq {y m : A} (hy : y ∈ M) (hm : m ∈ M) : ∃ c, y * m = c * π ^ 2 := by
  obtain ⟨c₁, rfl⟩ := hgen y hy
  obtain ⟨c₂, rfl⟩ := hgen m hm
  obtain ⟨c₃, h₃⟩ := exists_mul_eq hd hM hπM hgen c₂
  exact ⟨c₁ * c₃, by rw [sq, mul_assoc c₁, ← mul_assoc π, h₃]; noncomm_ring⟩

/-- **Moving units past `π`.**  `v ∉ M` gives `π v = w π` with `w ∉ M`. -/
theorem exists_mul_eq_of_notMem {v : A} (hv : v ∉ M) : ∃ w ∉ M, π * v = w * π := by
  obtain ⟨w, hw⟩ := exists_mul_eq hd hM hπM hgen v
  refine ⟨w, fun hwM => ?_, hw⟩
  obtain ⟨a, ha⟩ := exists_one_sub_mul_mem' hd hM hv
  have hπa : π * a ∈ M := mul_mem_of_isMaximal hd hM hπM a
  obtain ⟨c₁, h₁⟩ := exists_mul_eq_sq hd hM hπM hgen hwM hπa
  obtain ⟨c₂, h₂⟩ := exists_mul_eq_sq hd hM hπM hgen hπM ha
  apply hstrict 1 (c₁ + c₂)
  rw [pow_one, add_mul, ← h₁, ← h₂]
  calc π = π * v * a + π * (1 - v * a) := by noncomm_ring
    _ = w * (π * a) + π * (1 - v * a) := by rw [hw, mul_assoc]
    _ = _ := rfl

theorem exists_pow_mul_eq_of_notMem {v : A} (hv : v ∉ M) :
    ∀ j : ℕ, ∃ w ∉ M, π ^ j * v = w * π ^ j
  | 0 => ⟨v, hv, by simp⟩
  | j + 1 => by
    obtain ⟨w₁, hw₁, h₁⟩ := exists_pow_mul_eq_of_notMem hv j
    obtain ⟨w₂, hw₂, h₂⟩ := exists_mul_eq_of_notMem hd hM hπM hgen hstrict hw₁
    exact ⟨w₂, hw₂, by rw [pow_succ', mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]⟩

omit hd hπM in
/-- `h ∉ M` gives `h πⁿ ∉ A πⁿ⁺¹`. -/
theorem mul_pow_ne {h : A} (hh : h ∉ M) (n : ℕ) (c : A) : h * π ^ n ≠ c * π ^ (n + 1) := by
  intro heq
  obtain ⟨a, ha⟩ := exists_one_sub_mul_mem hM hh
  obtain ⟨c', hc'⟩ := hgen _ ha
  apply hstrict n (a * c + c')
  calc π ^ n = a * (h * π ^ n) + (1 - a * h) * π ^ n := by noncomm_ring
    _ = (a * c + c') * π ^ (n + 1) := by
      rw [heq, hc', pow_succ' π n]; noncomm_ring

omit hd hM hπM hstrict in
/-- Every element outside `⋂ A πⁿ` is `u πʲ` with `u ∉ M`. -/
theorem exists_order {x : A} : ∀ n : ℕ, (¬ ∃ c, x = c * π ^ n) → ∃ j, ∃ u ∉ M, x = u * π ^ j
  | 0, h => absurd ⟨x, by simp⟩ h
  | n + 1, h => by
    by_cases hn : ∃ c, x = c * π ^ n
    · obtain ⟨c, rfl⟩ := hn
      refine ⟨n, c, fun hc => h ?_, rfl⟩
      obtain ⟨c', rfl⟩ := hgen c hc
      exact ⟨c', by rw [pow_succ', mul_assoc]⟩
    · exact exists_order n hn

/-- **`Q_M = ⋂ A πⁿ` is a cp ideal strictly inside `M`.** -/
theorem isCP_pow : IsCP {x : A | ∀ n : ℕ, ∃ c, x = c * π ^ n} where
  zero_mem n := ⟨0, by simp⟩
  add_mem {x y} hx hy n := by
    obtain ⟨c, rfl⟩ := hx n
    obtain ⟨c', hc'⟩ := hy n
    exact ⟨c + c', by rw [hc', add_mul]⟩
  mul_left r x hx n := by
    obtain ⟨c, rfl⟩ := hx n
    exact ⟨r * c, by rw [mul_assoc]⟩
  mul_right {x} r hx n := by
    obtain ⟨c, rfl⟩ := hx n
    obtain ⟨r', hr'⟩ := exists_pow_mul_eq (exists_mul_eq hd hM hπM hgen) n r
    exact ⟨c * r', by rw [mul_assoc, hr', mul_assoc]⟩
  one_not_mem h := by
    obtain ⟨c, hc⟩ := h 1
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hc ▸ M.mul_mem_left c (by simpa using hπM)))
  mem_or_mem {x y} h := by
    by_contra hcon
    simp only [Set.mem_ofPred_eq, not_or, not_forall] at hcon
    obtain ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩ := hcon
    obtain ⟨j, u, hu, rfl⟩ := exists_order hgen n₁ hn₁
    obtain ⟨k, v, hv, rfl⟩ := exists_order hgen n₂ hn₂
    obtain ⟨w, hw, hwv⟩ := exists_pow_mul_eq_of_notMem hd hM hπM hgen hstrict hv j
    have huw : u * w ∉ M := fun hmem =>
      ((isCP_of_isMaximal hd hM).mem_or_mem hmem).elim hu hw
    obtain ⟨c, hc⟩ := h (j + k + 1)
    apply mul_pow_ne hM hgen hstrict huw (j + k) c
    rw [← hc, pow_add]
    calc u * w * (π ^ j * π ^ k) = u * (w * π ^ j) * π ^ k := by noncomm_ring
      _ = u * π ^ j * (v * π ^ k) := by rw [← hwv]; noncomm_ring

omit hd hM hgen hstrict in
theorem pow_subset : {x : A | ∀ n : ℕ, ∃ c, x = c * π ^ n} ⊆ M := fun x hx => by
  obtain ⟨c, rfl⟩ := hx 1
  exact M.mul_mem_left c (by simpa using hπM)

omit hd hM hgen in
theorem pow_ne : {x : A | ∀ n : ℕ, ∃ c, x = c * π ^ n} ≠ M := fun h => by
  have : π ∈ {x : A | ∀ n : ℕ, ∃ c, x = c * π ^ n} := h ▸ hπM
  obtain ⟨c, hc⟩ := this 2
  exact hstrict 1 c (by simpa using hc)

end Pow

/-! ### The minimal cp ideals meet in `0`; the ring is a domain -/

/-- **`C = 0`.**  In a left distributive ring with right ACCP and finitely many maximal left
ideals, each of which properly contains a cp ideal, the intersection of the minimal cp ideals
is `0`. -/
theorem eq_zero_of_forall_isMinCP (hd : P_104.left A) (h88 : P_88.right A)
    (hfin : {M : Ideal A | M.IsMaximal}.Finite)
    (hQ : ∀ M : Ideal A, M.IsMaximal → ∃ Q : Set A, IsCP Q ∧ Q ⊆ M ∧ Q ≠ M) {z : A}
    (hz : ∀ P : Set A, IsMinCP P → z ∈ P) : z = 0 := by
  classical
  have hfinP := finite_isMinCP_of_finite_isMaximal hd hfin
  set J : Set A := {x | ∀ M : Ideal A, M.IsMaximal → x ∈ M} with hJdef
  have hJP : ∀ P ∈ hfinP.toFinset, ¬ J ⊆ P := by
    intro P hP hJ
    have hPmin : IsMinCP P := (Set.Finite.mem_toFinset _).mp hP
    obtain ⟨M, hM, hMP⟩ : ∃ M : Ideal A, M.IsMaximal ∧ (M : Set A) ⊆ P := by
      by_contra hcon
      push Not at hcon
      choose! m hm hmP using fun M (hM : M.IsMaximal) => Set.not_subset.mp (hcon M hM)
      let L := hfin.toFinset.toList.map m
      have hLJ : L.prod ∈ J := fun M hM => (isCP_of_isMaximal hd hM).prod_mem _
        ⟨m M, List.mem_map.mpr ⟨M, Finset.mem_toList.mpr ((Set.Finite.mem_toFinset _).mpr hM),
          rfl⟩, hm M hM⟩
      exact hPmin.1.prod_not_mem L (fun y hy => by
        obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hy
        exact hmP M ((Set.Finite.mem_toFinset _).mp (Finset.mem_toList.mp hM))) (hJ hLJ)
    obtain ⟨Q, hQcp, hQM, hQne⟩ := hQ M hM
    have hQP : Q = P := hPmin.2 Q hQcp (hQM.trans hMP)
    exact hQne (Set.Subset.antisymm hQM (hQP ▸ hMP))
  obtain ⟨t, htJ, htP⟩ := exists_forall_not_mem (I := J) (fun M _ => M.zero_mem)
    (fun x hx y hy M hM => M.add_mem (hx M hM) (hy M hM))
    (fun x hx y _ M hM => mul_mem_of_isMaximal hd hM (hx M hM) y) hfinP.toFinset
    (fun P hP => ((Set.Finite.mem_toFinset _).mp hP).1) hJP
  set C : Set A := {x | ∀ P : Set A, IsMinCP P → x ∈ P} with hCdef
  have hCJ : ∀ x ∈ C, x ∈ J := fun x hx M hM => by
    obtain ⟨P, hP, hPM⟩ := exists_isMinCP_subset (isCP_of_isMaximal hd hM)
    exact hPM (hx P hP)
  have htP' : ∀ P : Set A, IsMinCP P → t ∉ P := fun P hP =>
    htP P ((Set.Finite.mem_toFinset _).mpr hP)
  have hstep : ∀ y ∈ C, ∃ r ∈ C, y = r * t := by
    intro y hy
    obtain ⟨α, c, d, h1, h2⟩ := DistributiveHelpers.exists_stephenson hd y t
    have h1α : 1 - α ∈ C := fun P hP =>
      (hP.1.mem_or_mem (h2 ▸ hP.1.mul_left d (hy P hP))).resolve_right (htP' P hP)
    have hαu : IsUnit α := isUnit_of_forall_notMem hd fun M hM hαM =>
      hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
        simpa using M.add_mem hαM (hCJ _ h1α M hM)))
    obtain ⟨β, hβ⟩ := hαu.exists_left_inv
    have hy' : y = β * c * t := by rw [mul_assoc, ← h1, ← mul_assoc, hβ, one_mul]
    refine ⟨β * c, fun P hP => ?_, hy'⟩
    exact (hP.1.mem_or_mem (hy' ▸ hy P hP)).resolve_right (htP' P hP)
  obtain ⟨x, y, m, u, ⟨-, n, hxn⟩, -, rfl, hxy, hyx⟩ := exists_back h88
    (p := fun y => y ∈ C ∧ ∃ n : ℕ, z = y * t ^ n) (q := fun m => m = t)
    (fun x ⟨hxC, n, hn⟩ => by
      obtain ⟨r, hr, hrx⟩ := hstep x hxC
      exact ⟨r, t, ⟨hr, n + 1, by rw [hn, hrx, pow_succ', mul_assoc]⟩, rfl, hrx⟩)
    ⟨hz, 0, by simp⟩
  have h0 : x * (1 - u * m) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hyx, ← hxy, sub_self]
  have hunit : IsUnit (1 - u * m) := isUnit_of_forall_notMem hd fun M hM hmem =>
    hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
      simpa using M.add_mem hmem (M.mul_mem_left u (htJ M hM))))
  obtain ⟨w, hw⟩ := hunit.exists_right_inv
  have hx0 : x = 0 := by
    calc x = x * ((1 - u * m) * w) := by rw [hw, mul_one]
      _ = 0 := by rw [← mul_assoc, h0, zero_mul]
  rw [hxn, hx0, zero_mul]

/-- **Domain.**  An indecomposable left distributive ring with finitely many minimal cp ideals
meeting in `0` has no zero divisors. -/
theorem eq_zero_or_eq_zero_of_isMinCP [Nontrivial A] (hd : P_104.left A)
    (hfinP : {P : Set A | IsMinCP P}.Finite)
    (hind : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hC : ∀ z : A, (∀ P : Set A, IsMinCP P → z ∈ P) → z = 0) {a b : A} (hab : a * b = 0) :
    a = 0 ∨ b = 0 := by
  obtain ⟨m, Q, e, hQmin, hQall, hco, -, hQe, hQe'⟩ :=
    exists_decomposition hd hfinP fun z hz => by rw [hC z hz]; exact IsNilpotent.zero
  have huniq : ∀ i j : Fin m, i = j := by
    intro i j
    by_contra hij
    rcases hind (e i) (hco.idem i) with h | h
    · exact (hQmin i).1.one_not_mem (by simpa [h] using hQe i)
    · exact (hQmin j).1.one_not_mem (by simpa [h] using hQe' i j hij)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  obtain ⟨P₀, hP₀, -⟩ := exists_isMinCP_subset (isCP_of_isMaximal hd hM)
  have hall : ∀ P, IsMinCP P → P = P₀ := fun P hP => by
    obtain ⟨i, rfl⟩ := hQall P hP
    obtain ⟨j, hj⟩ := hQall P₀ hP₀
    rw [huniq i j, hj]
  rcases hP₀.1.mem_or_mem (hab ▸ hP₀.1.zero_mem) with h | h
  · exact Or.inl (hC a fun P hP => (hall P hP) ▸ h)
  · exact Or.inr (hC b fun P hP => (hall P hP) ▸ h)

/-! ### Domains: `⋂ A πⁿ = 0` and left ACCP -/

/-- In a domain with right ACCP, `⋂ A πⁿ = 0` for `π` a non-left-invertible element with
`π ≠ 0`. -/
theorem eq_zero_of_forall_pow (h88 : P_88.right A) (hdom : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0)
    {π : A} (hπ0 : π ≠ 0) (hπ1 : ∀ u : A, u * π ≠ 1) {z : A}
    (hz : ∀ n : ℕ, ∃ c, z = c * π ^ n) : z = 0 := by
  have hcancel : ∀ a b : A, a * π = b * π → a = b := fun a b h => by
    rcases hdom (a - b) π (by rw [sub_mul, h, sub_self]) with h' | h'
    · exact sub_eq_zero.mp h'
    · exact absurd h' hπ0
  obtain ⟨x, y, m, u, ⟨-, n, hxn⟩, -, rfl, hxy, hyx⟩ := exists_back h88
    (p := fun y => (∀ n : ℕ, ∃ c, y = c * π ^ n) ∧ ∃ n : ℕ, z = y * π ^ n) (q := fun m => m = π)
    (fun x ⟨hxQ, n, hn⟩ => by
      obtain ⟨c, hc⟩ := hxQ 1
      refine ⟨c, π, ⟨fun k => ?_, n + 1, by rw [hn, hc, pow_one, pow_succ', mul_assoc]⟩, rfl,
        by rw [hc, pow_one]⟩
      obtain ⟨c', hc'⟩ := hxQ (k + 1)
      exact ⟨c', hcancel _ _ (by rw [← pow_one π, ← hc, hc', pow_succ, mul_assoc, pow_one])⟩)
    ⟨hz, 0, by simp⟩
  have h0 : x * (1 - u * m) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, ← hyx, ← hxy, sub_self]
  rcases hdom _ _ h0 with h | h
  · rw [hxn, h, zero_mul]
  · exact absurd (sub_eq_zero.mp h).symm (hπ1 u)

/-- `x ∈ A πⁿ`. -/
def Dv (π : A) (n : ℕ) (x : A) : Prop := ∃ c, x = c * π ^ n

theorem Dv.mono {π x : A} {j k : ℕ} (h : Dv π k x) (hjk : j ≤ k) : Dv π j x := by
  obtain ⟨c, rfl⟩ := h
  refine ⟨c * π ^ (k - j), ?_⟩
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjk]

open Classical in
/-- One more than the order of `x` at `π`: the least `n` with `x ∉ A πⁿ` (`0` if none). -/
noncomputable def ordN (π x : A) : ℕ :=
  if h : ∃ n, ¬ Dv π n x then Nat.find h else 0

theorem not_dv_ordN {π x : A} (h : ∃ n, ¬ Dv π n x) : ¬ Dv π (ordN π x) x := by
  classical
  have : ordN π x = Nat.find h := by simp only [ordN, h, dite_true]
  rw [this]
  exact Nat.find_spec h

theorem lt_ordN {π x : A} (h : ∃ n, ¬ Dv π n x) {k : ℕ} (hk : Dv π k x) : k < ordN π x := by
  by_contra hle
  exact not_dv_ordN h (hk.mono (not_lt.mp hle))

theorem dv_ordN_sub_one {π x : A} (h : ∃ n, ¬ Dv π n x) : Dv π (ordN π x - 1) x := by
  classical
  have hpos : 0 < ordN π x := lt_ordN h ⟨x, by simp⟩
  have hmin := Nat.find_min h (m := ordN π x - 1) (by
    have : ordN π x = Nat.find h := by simp only [ordN, h, dite_true]
    omega)
  exact not_not.mp hmin

/-- **Left ACCP from orders.**  If every maximal left ideal `M` is `A π_M` (two-sided) with
`⋂ A π_Mⁿ = 0`, and there are finitely many, then `A` has ACC on principal left ideals. -/
theorem P_88_left_of_ord (hd : P_104.left A) (hfin : {M : Ideal A | M.IsMaximal}.Finite)
    (π : Ideal A → A) (hπM : ∀ M : Ideal A, M.IsMaximal → π M ∈ M)
    (hgen : ∀ M : Ideal A, M.IsMaximal → ∀ y ∈ M, ∃ c, y = c * π M)
    (hQ0 : ∀ M : Ideal A, M.IsMaximal → ∀ z : A, (∀ n : ℕ, ∃ c, z = c * π M ^ n) → z = 0) :
    P_88.left A := by
  classical
  have hex : ∀ M : Ideal A, M.IsMaximal → ∀ x : A, x ≠ 0 → ∃ n, ¬ Dv (π M) n x :=
    fun M hM x hx => by
      by_contra hcon
      push Not at hcon
      exact hx (hQ0 M hM x hcon)
  -- `x = c y` with `y ≠ 0`: the order does not drop, and rises at `M ∋ c`
  have hle : ∀ M : Ideal A, M.IsMaximal → ∀ c y : A, y ≠ 0 → c * y ≠ 0 →
      ordN (π M) y ≤ ordN (π M) (c * y) := fun M hM c y hy hcy => by
    obtain ⟨a, ha⟩ := dv_ordN_sub_one (hex M hM y hy)
    have := lt_ordN (hex M hM _ hcy) (k := ordN (π M) y - 1) ⟨c * a, by rw [mul_assoc, ← ha]⟩
    omega
  have hlt : ∀ M : Ideal A, M.IsMaximal → ∀ c y : A, c ∈ M → y ≠ 0 → c * y ≠ 0 →
      ordN (π M) y < ordN (π M) (c * y) := fun M hM c y hcM hy hcy => by
    have hpos : 0 < ordN (π M) y := lt_ordN (hex M hM y hy) ⟨y, by simp⟩
    obtain ⟨a, ha⟩ := dv_ordN_sub_one (hex M hM y hy)
    obtain ⟨c', rfl⟩ := hgen M hM c hcM
    obtain ⟨a', ha'⟩ := exists_mul_eq hd hM (hπM M hM) (hgen M hM) a
    have hp : π M ^ ordN (π M) y = π M * π M ^ (ordN (π M) y - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    have := lt_ordN (hex M hM _ hcy) (k := ordN (π M) y) ⟨c' * a', by
      rw [hp]
      conv_lhs => rw [ha]
      rw [mul_assoc c', ← mul_assoc (π M) a, ha']
      noncomm_ring⟩
    exact this
  let V : A → ℕ := fun x => ∑ M ∈ hfin.toFinset, ordN (π M) x
  change WellFoundedGT {I : Ideal A // I.IsPrincipal}
  rw [WellFoundedGT, wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨f, hf⟩ => ?_⟩
  choose a ha using fun n => (f n).property.principal
  have hspan : ∀ n, (f n).val = Ideal.span {a n} := ha
  have hstrict : ∀ n, Ideal.span {a n} < (Ideal.span {a (n + 1)} : Ideal A) := fun n => by
    rw [← hspan, ← hspan]; exact hf n
  have hmem : ∀ n, ∃ c, c * a (n + 1) = a n := fun n =>
    Ideal.mem_span_singleton'.mp ((hstrict n).le (Ideal.subset_span rfl))
  choose c hc using hmem
  have hnot : ∀ n, ¬ ∃ w, w * a n = a (n + 1) := fun n ⟨w, hw⟩ =>
    (hstrict n).not_ge ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_span_singleton'.mpr ⟨w, hw⟩))
  have hne : ∀ n, a (n + 1) ≠ 0 := fun n h0 =>
    (hstrict n).not_ge (by rw [h0, Ideal.span_singleton_eq_bot.mpr rfl]; exact bot_le)
  have hcM : ∀ n, ∃ M : Ideal A, M.IsMaximal ∧ c n ∈ M := fun n => by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ := exists_mul_eq_one_of_forall_notMem hcon
    exact hnot n ⟨w, by rw [← hc n, ← mul_assoc, hw, one_mul]⟩
  have hdec : ∀ n, V (a (n + 2)) < V (a (n + 1)) := fun n => by
    obtain ⟨M, hM, hcnM⟩ := hcM (n + 1)
    refine Finset.sum_lt_sum (fun N hN => ?_) ⟨M, (Set.Finite.mem_toFinset _).mpr hM, ?_⟩
    · have := hle N ((Set.Finite.mem_toFinset _).mp hN) (c (n + 1)) (a (n + 2)) (hne _)
        (by rw [hc]; exact hne n)
      rwa [hc] at this
    · have := hlt M hM (c (n + 1)) (a (n + 2)) hcnM (hne _) (by rw [hc]; exact hne n)
      rwa [hc] at this
  obtain ⟨n, hn⟩ := (wellFounded_lt (α := ℕ)).not_rel_apply_succ fun n => V (a (n + 1))
  exact hn (hdec n)

/-! ### Assembly -/

/-- **The indecomposable case.**  An indecomposable semilocal left distributive ring with right
ACCP is a left principal ideal ring: a local one is a left chain ring (`T_100813`), a nonlocal
one is a domain whose maximal ideals are principal with `⋂ Mⁿ = 0`. -/
theorem P_66_left_of_indecomposable [Nontrivial A] (h24 : P_24 A) (hd : P_104.left A)
    (h88 : P_88.right A) (hind : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) :
    P_66.left A := by
  classical
  have hfin := finite_isMaximal_of_P_24 hd h24
  have hb : P_67.left A := T_100559_left ⟨hd, T_100 h24⟩
  by_cases hloc : ∃ M₀ : Ideal A, M₀.IsMaximal ∧ ∀ M : Ideal A, M.IsMaximal → M = M₀
  · obtain ⟨M₀, hM₀, hall⟩ := hloc
    have : IsLocalRing A := isLocalRing_of_forall_subset (isCP_of_isMaximal hd hM₀)
      fun M hM => by rw [hall M hM]
    exact T_100813 ⟨DistributiveCrossNoeth.P_76_left_of_local hd, h88⟩
  have hnl : ∀ M : Ideal A, M.IsMaximal → ∃ N : Ideal A, N.IsMaximal ∧ N ≠ M := by
    intro M hM
    by_contra hcon
    push Not at hcon
    exact hloc ⟨M, hM, fun N hN => hcon N hN⟩
  have hdata : ∀ M : Ideal A, M.IsMaximal → ∃ π ∈ M, (∀ y ∈ M, ∃ c, y = c * π) ∧
      ∀ (n : ℕ) (c : A), π ^ n ≠ c * π ^ (n + 1) := by
    intro M hM
    obtain ⟨π, hπM, hπN, hπ2⟩ := exists_pi hd h88 hind hnl hfin hM
    exact ⟨π, hπM, fun y hy => eq_mul_of_mem hd hb hM hπN hπ2 hπM hy,
      pow_ne_mul_pow_succ hd h88 hind hnl hM hπM hπN⟩
  choose! π hπM hgen hstrict using hdata
  have hQ : ∀ M : Ideal A, M.IsMaximal → ∃ Q : Set A, IsCP Q ∧ Q ⊆ M ∧ Q ≠ M := fun M hM =>
    ⟨_, isCP_pow hd hM (hπM M hM) (hgen M hM) (hstrict M hM), pow_subset (hπM M hM),
      pow_ne (hπM M hM) (hstrict M hM)⟩
  have hdom : ∀ a b : A, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab =>
    eq_zero_or_eq_zero_of_isMinCP hd (finite_isMinCP_of_finite_isMaximal hd hfin) hind
      (fun z hz => eq_zero_of_forall_isMinCP hd h88 hfin hQ hz) hab
  have h88l : P_88.left A := P_88_left_of_ord hd hfin π hπM hgen fun M hM z hz =>
    eq_zero_of_forall_pow h88 hdom (fun h0 => hstrict M hM 1 0 (by simp [h0]))
      (fun u hu => hM.ne_top ((Ideal.eq_top_iff_one M).mpr (hu ▸ M.mul_mem_left u (hπM M hM))))
      hz
  exact T_221.mpr ⟨h88l, hb⟩

/-- The corner of a central idempotent `≠ 1` has fewer maximal left ideals. -/
theorem ncard_lt_of_corner {k : ℕ} {e : Fin k → A} (hco : CompleteOrthogonalIdempotents e)
    (hcen : ∀ i, IsMulCentral (e i)) (hfin : {M : Ideal A | M.IsMaximal}.Finite) (i : Fin k)
    (hi : e i ≠ 1) :
    {M : Ideal (hco.idem i).Corner | M.IsMaximal}.ncard < {M : Ideal A | M.IsMaximal}.ncard := by
  let π : A →+* (hco.idem i).Corner :=
    (Pi.evalRingHom (fun j => (hco.idem j).Corner) i).comp
      (hco.ringEquivOfIsMulCentral hcen).toRingHom
  have hπ : ∀ a, (π a).val = e i * a * e i := fun a => rfl
  have hπsurj : Function.Surjective π := fun c => ⟨c.val, Subtype.ext (by
    rw [hπ]
    obtain ⟨h1, h2⟩ := (Subsemigroup.mem_corner_iff (hco.idem i)).mp c.property
    rw [h1, h2])⟩
  have hker : π (1 - e i) = 0 := Subtype.ext (by
    rw [hπ, mul_sub, mul_one, (hco.idem i).eq, sub_self, zero_mul]; rfl)
  obtain ⟨M₀, hM₀, hle⟩ := Ideal.exists_le_maximal (Ideal.span {e i}) (by
    intro htop
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
    apply hi
    have : 1 - e i = a * e i * (1 - e i) := by rw [ha, one_mul]
    rw [mul_assoc, mul_sub, mul_one, (hco.idem i).eq, sub_self, mul_zero] at this
    exact (sub_eq_zero.mp this).symm)
  have hsub : Ideal.comap π '' {M : Ideal (hco.idem i).Corner | M.IsMaximal} ⊂
      {M : Ideal A | M.IsMaximal} := by
    refine ⟨?_, fun h => ?_⟩
    · rintro _ ⟨M, hM, rfl⟩
      have : M.IsMaximal := hM
      exact Ideal.comap_isMaximal_of_surjective π hπsurj
    · obtain ⟨M, -, hMeq⟩ := h hM₀
      have h1 : 1 - e i ∈ M₀ := by
        rw [← hMeq, Ideal.mem_comap, hker]; exact Submodule.zero_mem _
      exact hM₀.ne_top ((Ideal.eq_top_iff_one _).mpr (by
        simpa using M₀.add_mem h1 (hle (Ideal.subset_span rfl))))
  rw [← Set.ncard_image_of_injective _ (Ideal.comap_injective_of_surjective π hπsurj)]
  exact Set.ncard_lt_ncard hsub hfin

theorem P_66_left_aux (n : ℕ) : ∀ (A : Type u) [Ring A],
    {M : Ideal A | M.IsMaximal}.ncard = n → P_24 A → P_104.left A → P_88.right A →
      P_66.left A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ hn h24 hd h88
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact (⟨fun I => ⟨0, Subsingleton.elim _ _⟩⟩ : IsPrincipalIdealRing A)
  by_cases hdec : ∃ e : A, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1
  · obtain ⟨e, he, he0, he1⟩ := hdec
    have hco := CompleteOrthogonalIdempotents.of_isIdempotentElem he
    have hcen : ∀ i, IsMulCentral (![e, 1 - e] i) := fun i =>
      Semigroup.mem_center_iff.mpr fun z =>
        (isCentral_of_isIdempotentElem_of_distrib hd (hco.idem i) z).symm
    have hne : ∀ i, ![e, 1 - e] i ≠ 1 := by
      intro i
      fin_cases i
      · exact he1
      · simpa [sub_eq_self] using he0
    refine PIRNIDecomposition.left_of_ringEquiv_pi MP_5_P_66 (fun i => (hco.idem i).Corner)
      (hco.ringEquivOfIsMulCentral hcen) fun i => ?_
    exact ih _ (hn ▸ ncard_lt_of_corner hco hcen (finite_isMaximal_of_P_24 hd h24) i (hne i)) _
      rfl (MP_7_P_24 (hco.idem i) h24) (MP_7_P_104 (hco.idem i) hd)
      (ACCPCorner.P_88_right_corner (hco.idem i) h88)
  · push Not at hdec
    exact P_66_left_of_indecomposable h24 hd h88 fun e he => by
      by_contra h
      push Not at h
      exact h.2 (hdec e he h.1)

/-- **T_101329 (engine).**  A semilocal left distributive ring with ACC on principal right ideals
is a left principal ideal ring. -/
theorem P_66_left (h24 : P_24 A) (hd : P_104.left A) (h88 : P_88.right A) : P_66.left A :=
  P_66_left_aux _ A rfl h24 hd h88

end SemilocalDistACCP

end DartLean
