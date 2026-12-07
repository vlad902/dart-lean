module

public import DartLean.Slop.PI.PITNilpotent
public import DartLean.Slop.PI.PISemiprimeNil
public import DartLean.Slop.Socle.MarkovMaxPICoreRing
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_22.Def
public import DartLean.Slop.RingProperties.P_89.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100853` — PI ∧ nil radical ∧ ACC on left annihilators ⟹ nilpotent radical

**Source.**  I. N. Herstein, L. Small, *Nil rings satisfying certain chain conditions: an
addendum*, Canad. J. Math. 18 (1966) 300–302, Theorem 1: a nil ring satisfying a multilinear
identity with a unit coefficient and ACC on left annihilators is nilpotent.  `P_51` (a monic
identity) yields such a multilinear identity with coefficient `1`
(`P51.Regev.exists_perm_identity`).  Apply the theorem to the nil ring `J = J(R)`.

**Proof as formalized** (`HSNilPI.exists_PJ_subset`).  Everything happens inside a unital ring
`A` with a two-sided ideal `J`, modulo a two-sided ideal `K` ("`J ⧸ K`"), so the passage to
factor rings never leaves `A`.  The induction is over the partial identities `f_m` of
`P51.partialPI` (`f_d` is the identity, `f_0 = 1`).  We use the chain condition in the form
"DCC on the relative left annihilators `{a ∈ J | a X ⊆ K}`"; by the Galois correspondence it is
equivalent to ACC on the relative right annihilators `{a ∈ J | X a ⊆ K}`.  The mirror image of
Herstein–Small's argument (the theorem is applied to `Rᵐᵒᵖ`) runs:

1. The right annihilators `T_k = {a ∈ J | J^{k+1} a ⊆ K}` ascend, so `T_k = T_{k+1}` for some `k`.
   Put `U = T_k ⊇ K ∩ J`.  Then `a ∈ J`, `J a ⊆ U` force `a ∈ U`, and the chain condition passes
   to `U` (a relative right annihilator modulo `U` is one modulo `K`).
2. If `J ⊄ U`, there is `y ∈ J ∖ U` with `y J ⊆ U` (Herstein–Small 1964, Lemma 2): take a finite
   `S ⊆ J` with `{a ∈ J | a S ⊆ U}` minimal, so it kills all of `J` on the right; `J` lies in
   the prime radical (`PISemiprimeNil.mem_primeRadical_of_mul_left_closed`), so products of
   elements of `S` vanish from some length on (Levitzki,
   `MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical`), and a longest product outside
   `U` lies in that annihilator.
3. Peeling the last variable of `f_{m+1}` at such `y` gives `f_m(J) ⊆ V = {x | x y ⊆ U for all
   y ∈ J with y J ⊆ U}`; the chain condition passes to `V` (a relative left annihilator modulo `V`
   is one modulo `U`).  By induction `J^{n+1} ⊆ V`, so `J^{n+1} y ⊆ U`, and step 1 walks this
   down to `y ∈ U`: a contradiction.  So `J ⊆ U`, i.e. `J^{k+2} ⊆ K`.

At the end, `J(R)` has all products of a fixed length zero, so it is left T-nilpotent, and
`FisherNil.isNilpotent_of_isLeftTNilpotent` (ACC on left annihilators) makes it nilpotent.

The step "ACC on annihilators passes to `R ⧸ r(A)`" in Herstein–Small 1966 cites their 1964
Lemma 3, stated there for a left-annihilator ideal; for the right-annihilator ideal `r(A)` one
needs the mirrored lemma (`R ⧸ r(A)` inherits DCC on right annihilators), which is what the
relative formulation above makes explicit.
-/

namespace HSNilPI

open P51 PITNil MulOpposite

variable {A : Type*} [Ring A] (J : TwoSidedIdeal A)

/-- `PJ J n`: the products `x₀ x₁ ⋯ xₙ` of `n + 1` elements of `J`. -/
def PJ : ℕ → Set A
  | 0 => (J : Set A)
  | n + 1 => {p | ∃ x ∈ J, ∃ q ∈ PJ n, p = x * q}

/-- Relative left annihilator: `{a ∈ J | a X ⊆ K}`. -/
def LA (K : TwoSidedIdeal A) (X : Set A) : Set A := {a | a ∈ J ∧ ∀ x ∈ X, a * x ∈ K}

/-- Relative right annihilator: `{a ∈ J | X a ⊆ K}`. -/
def RA (K : TwoSidedIdeal A) (X : Set A) : Set A := {a | a ∈ J ∧ ∀ x ∈ X, x * a ∈ K}

/-- The relative left annihilators of subsets of `J`. -/
def Lfam (K : TwoSidedIdeal A) : Set (Set A) := {s | ∃ X ⊆ (J : Set A), s = LA J K X}

/-- The relative right annihilators of subsets of `J`. -/
def Rfam (K : TwoSidedIdeal A) : Set (Set A) := {s | ∃ X ⊆ (J : Set A), s = RA J K X}

/-- DCC on relative left annihilators. -/
def DccL (K : TwoSidedIdeal A) : Prop := WellFounded fun s t : Lfam J K => s.val ⊂ t.val

/-- ACC on relative right annihilators. -/
def AccR (K : TwoSidedIdeal A) : Prop := WellFounded fun s t : Rfam J K => t.val ⊂ s.val

/-- `J` is locally nilpotent: for a finite `S ⊆ J`, long enough products from `S` vanish. -/
def LocNil : Prop :=
  ∀ S : Finset A, (↑S : Set A) ⊆ J → ∃ q : ℕ, ∀ l : List A, l.length = q →
    (∀ x ∈ l, x ∈ S) → l.prod = 0

variable {J}

/-! ### Products -/

theorem PJ_subset : ∀ n, PJ J n ⊆ J
  | 0 => fun _ h => h
  | _ + 1 => by
    rintro _ ⟨x, hx, q, -, rfl⟩
    exact J.mul_mem_right x q hx

theorem PJ_mul_right : ∀ n, ∀ p ∈ PJ J n, ∀ r : A, p * r ∈ PJ J n
  | 0 => fun p hp r => J.mul_mem_right p r hp
  | n + 1 => by
    rintro _ ⟨x, hx, q, hq, rfl⟩ r
    exact ⟨x, hx, q * r, PJ_mul_right n q hq r, by rw [mul_assoc]⟩

theorem PJ_snoc : ∀ n, ∀ p ∈ PJ J n, ∀ z ∈ J, p * z ∈ PJ J (n + 1)
  | 0 => fun p hp z hz => ⟨p, hp, z, hz, rfl⟩
  | n + 1 => by
    rintro _ ⟨x, hx, q, hq, rfl⟩ z hz
    exact ⟨x, hx, q * z, PJ_snoc n q hq z hz, by rw [mul_assoc]⟩

theorem PJ_unsnoc : ∀ n, ∀ p ∈ PJ J (n + 1), ∃ q ∈ PJ J n, ∃ z ∈ J, p = q * z
  | 0 => by
    rintro _ ⟨x, hx, q, hq, rfl⟩
    exact ⟨x, hx, q, hq, rfl⟩
  | n + 1 => by
    rintro _ ⟨x, hx, q, hq, rfl⟩
    obtain ⟨q', hq', z, hz, rfl⟩ := PJ_unsnoc n q hq
    exact ⟨x * q', ⟨x, hx, q', hq', rfl⟩, z, hz, by rw [mul_assoc]⟩

theorem list_prod_mem : ∀ l : List A, l ≠ [] → (∀ x ∈ l, x ∈ J) → l.prod ∈ J
  | [], h, _ => absurd rfl h
  | x :: l, _, hl => by
    rw [List.prod_cons]
    exact J.mul_mem_right x _ (hl x (by simp))

/-! ### The Galois correspondence -/

theorem LA_subset (K : TwoSidedIdeal A) (X : Set A) : LA J K X ⊆ J := fun _ h => h.1

theorem RA_subset (K : TwoSidedIdeal A) (X : Set A) : RA J K X ⊆ J := fun _ h => h.1

theorem LA_anti {K : TwoSidedIdeal A} {X Y : Set A} (h : X ⊆ Y) : LA J K Y ⊆ LA J K X :=
  fun _ ha => ⟨ha.1, fun x hx => ha.2 x (h hx)⟩

theorem RA_anti {K : TwoSidedIdeal A} {X Y : Set A} (h : X ⊆ Y) : RA J K Y ⊆ RA J K X :=
  fun _ ha => ⟨ha.1, fun x hx => ha.2 x (h hx)⟩

theorem subset_RA_LA {K : TwoSidedIdeal A} {X : Set A} (hX : X ⊆ J) :
    X ⊆ RA J K (LA J K X) :=
  fun x hx => ⟨hX hx, fun _ ha => ha.2 x hx⟩

theorem subset_LA_RA {K : TwoSidedIdeal A} {X : Set A} (hX : X ⊆ J) :
    X ⊆ LA J K (RA J K X) :=
  fun x hx => ⟨hX hx, fun _ ha => ha.2 x hx⟩

theorem mem_Lfam_subset {K : TwoSidedIdeal A} {s : Set A} (hs : s ∈ Lfam J K) : s ⊆ J := by
  obtain ⟨X, -, rfl⟩ := hs
  exact LA_subset K X

theorem mem_Rfam_subset {K : TwoSidedIdeal A} {s : Set A} (hs : s ∈ Rfam J K) : s ⊆ J := by
  obtain ⟨X, -, rfl⟩ := hs
  exact RA_subset K X

theorem LA_RA_of_mem_Lfam {K : TwoSidedIdeal A} {s : Set A} (hs : s ∈ Lfam J K) :
    LA J K (RA J K s) = s := by
  obtain ⟨X, hX, rfl⟩ := hs
  exact subset_antisymm (LA_anti (subset_RA_LA hX)) (subset_LA_RA (LA_subset K X))

theorem RA_LA_of_mem_Rfam {K : TwoSidedIdeal A} {s : Set A} (hs : s ∈ Rfam J K) :
    RA J K (LA J K s) = s := by
  obtain ⟨X, hX, rfl⟩ := hs
  exact subset_antisymm (RA_anti (subset_LA_RA hX)) (subset_RA_LA (RA_subset K X))

theorem dccL_of_accR {K : TwoSidedIdeal A} (h : AccR J K) : DccL J K := by
  let φ : Lfam J K → Rfam J K := fun s => ⟨RA J K s.val, s.val, mem_Lfam_subset s.property, rfl⟩
  refine Subrelation.wf (fun {s t} hst => ?_) (InvImage.wf φ h)
  change RA J K t.val ⊂ RA J K s.val
  refine (RA_anti hst.subset).ssubset_of_not_subset fun hsub => hst.not_subset ?_
  rw [← LA_RA_of_mem_Lfam t.property, ← LA_RA_of_mem_Lfam s.property]
  exact LA_anti hsub

theorem accR_of_dccL {K : TwoSidedIdeal A} (h : DccL J K) : AccR J K := by
  let ψ : Rfam J K → Lfam J K := fun s => ⟨LA J K s.val, s.val, mem_Rfam_subset s.property, rfl⟩
  refine Subrelation.wf (fun {s t} hst => ?_) (InvImage.wf ψ h)
  change LA J K s.val ⊂ LA J K t.val
  refine (LA_anti hst.subset).ssubset_of_not_subset fun hsub => hst.not_subset ?_
  rw [← RA_LA_of_mem_Rfam t.property, ← RA_LA_of_mem_Rfam s.property]
  exact RA_anti hsub

theorem accR_mono {K K' : TwoSidedIdeal A} (h : AccR J K)
    (hsub : ∀ s ∈ Rfam J K', s ∈ Rfam J K) : AccR J K' :=
  Subrelation.wf (fun {_ _} hst => hst)
    (InvImage.wf (fun s : Rfam J K' => (⟨s.val, hsub _ s.property⟩ : Rfam J K)) h)

theorem dccL_mono {K K' : TwoSidedIdeal A} (h : DccL J K)
    (hsub : ∀ s ∈ Lfam J K', s ∈ Lfam J K) : DccL J K' :=
  Subrelation.wf (fun {_ _} hst => hst)
    (InvImage.wf (fun s : Lfam J K' => (⟨s.val, hsub _ s.property⟩ : Lfam J K)) h)

/-! ### The ideals `U` and `V` -/

variable (J) in
/-- `U = T_k = {a ∈ J | J^{k+1} a ⊆ K}` as a two-sided ideal. -/
def Uid (K : TwoSidedIdeal A) (k : ℕ) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' (RA J K (PJ J k))
    ⟨J.zero_mem, fun p _ => by rw [mul_zero]; exact K.zero_mem⟩
    (fun {x y} hx hy => ⟨J.add_mem hx.1 hy.1, fun p hp => by
      rw [mul_add]; exact K.add_mem (hx.2 p hp) (hy.2 p hp)⟩)
    (fun {x} hx => ⟨J.neg_mem hx.1, fun p hp => by rw [mul_neg]; exact K.neg_mem (hx.2 p hp)⟩)
    (fun {r x} hx => ⟨J.mul_mem_left r x hx.1, fun p hp => by
      rw [← mul_assoc]; exact hx.2 _ (PJ_mul_right k p hp r)⟩)
    (fun {x r} hx => ⟨J.mul_mem_right x r hx.1, fun p hp => by
      rw [← mul_assoc]; exact K.mul_mem_right _ _ (hx.2 p hp)⟩)

theorem mem_Uid {K : TwoSidedIdeal A} {k : ℕ} {x : A} : x ∈ Uid J K k ↔ x ∈ RA J K (PJ J k) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

variable (J) in
/-- `Ann U = {y ∈ J | y J ⊆ U}`. -/
def Ann (U : TwoSidedIdeal A) : Set A := {y | y ∈ J ∧ ∀ z ∈ J, y * z ∈ U}

variable (J) in
/-- `V = {x | x · Ann U ⊆ U}`. -/
def Vid (U : TwoSidedIdeal A) : TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {x | ∀ y ∈ Ann J U, x * y ∈ U}
    (fun y _ => by rw [zero_mul]; exact U.zero_mem)
    (fun hx hy y hy' => by rw [add_mul]; exact U.add_mem (hx y hy') (hy y hy'))
    (fun hx y hy => by rw [neg_mul]; exact U.neg_mem (hx y hy))
    (fun {r x} hx y hy => by rw [mul_assoc]; exact U.mul_mem_left _ _ (hx y hy))
    (fun {x r} hx y hy => by
      rw [mul_assoc]
      refine hx (r * y) ⟨J.mul_mem_left r y hy.1, fun z hz => ?_⟩
      rw [mul_assoc]
      exact U.mul_mem_left _ _ (hy.2 z hz))

theorem mem_Vid {U : TwoSidedIdeal A} {x : A} : x ∈ Vid J U ↔ ∀ y ∈ Ann J U, x * y ∈ U :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

/-! ### Peeling the last variable -/

/-- If `f_{m+1}` maps `J` into `U`, then `f_m` maps `J` into `Vid J U`. -/
theorem partialPI_mem_Vid {U : TwoSidedIdeal A} {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ} {m : ℕ}
    (hm : m + 1 ≤ d) (h : ∀ V : Fin d → A, (∀ i, V i ∈ J) → partialPI c (m + 1) hm V ∈ U)
    (V : Fin d → A) (hV : ∀ i, V i ∈ J) :
    partialPI c m (Nat.le_of_succ_le hm) V ∈ Vid J U := by
  rw [mem_Vid]
  rintro y ⟨hyJ, hyz⟩
  exact partialPI_mul_mem (J := (J : Set A)) (fun x r hx => J.mul_mem_right x r hx) hm h V hV
    hyJ hyz

theorem partialPI_mem_J {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ} {m : ℕ} (hm : m + 1 ≤ d)
    (V : Fin d → A) (hV : ∀ i, V i ∈ J) : partialPI c (m + 1) hm V ∈ J := by
  refine sum_mem fun σ _ => zsmul_mem (list_prod_mem _ ?_ fun x hx => ?_) _
  · simp [List.ofFn_succ]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hV _

/-! ### Herstein–Small, Lemma 2 -/

/-- If `J ⊄ U` and DCC holds on relative left annihilators modulo `U`, some `y ∈ J ∖ U` has
`y J ⊆ U`. -/
theorem exists_mem_Ann {U : TwoSidedIdeal A} (hdcc : DccL J U) (hloc : LocNil J)
    (hJU : ¬ ∀ a ∈ J, a ∈ U) : ∃ y ∈ Ann J U, y ∉ U := by
  classical
  push Not at hJU
  obtain ⟨a₀, ha₀J, ha₀U⟩ := hJU
  obtain ⟨s₀, hs₀mem, hmin⟩ := hdcc.has_min
    {s : Lfam J U | ∃ S : Finset A, (↑S : Set A) ⊆ J ∧ s.val = LA J U ↑S}
    ⟨⟨LA J U ∅, ∅, Set.empty_subset _, rfl⟩, ∅, by simp, by simp⟩
  obtain ⟨S₀, hS₀J, hs₀⟩ := hs₀mem
  have hkill : ∀ a ∈ LA J U ↑S₀, ∀ z ∈ J, a * z ∈ U := by
    intro a ha z hz
    have hJins : (↑(insert z S₀) : Set A) ⊆ J := by
      rw [Finset.coe_insert]
      exact Set.insert_subset hz hS₀J
    have hins : LA J U ↑(insert z S₀) ⊆ LA J U ↑S₀ :=
      LA_anti (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)
    have hnot := hmin ⟨LA J U ↑(insert z S₀), ↑(insert z S₀), hJins, rfl⟩
      ⟨insert z S₀, hJins, rfl⟩
    change ¬ (LA J U ↑(insert z S₀) ⊂ s₀.val) at hnot
    rw [hs₀] at hnot
    have heq : LA J U ↑S₀ ⊆ LA J U ↑(insert z S₀) := by
      by_contra hc
      exact hnot (hins.ssubset_of_not_subset hc)
    exact (heq ha).2 z (by simp)
  have hex : ∃ q, ∀ l : List A, l.length = q → (∀ x ∈ l, x ∈ S₀) → l.prod ∈ U := by
    obtain ⟨q, hq⟩ := hloc S₀ hS₀J
    exact ⟨q, fun l hl hlS => by rw [hq l hl hlS]; exact U.zero_mem⟩
  have hspec := Nat.find_spec hex
  rcases hq0 : Nat.find hex with _ | q'
  · rw [hq0] at hspec
    have h1 : (1 : A) ∈ U := by simpa using hspec [] rfl (by simp)
    exact absurd (by simpa using U.mul_mem_left a₀ 1 h1) ha₀U
  · have hnot : ¬ ∀ l : List A, l.length = q' → (∀ x ∈ l, x ∈ S₀) → l.prod ∈ U :=
      Nat.find_min hex (by omega)
    push Not at hnot
    obtain ⟨l, hlen, hlS, hlU⟩ := hnot
    rw [hq0] at hspec
    rcases l with _ | ⟨x, t⟩
    · -- every element of `S₀` lies in `U`, so `LA J U S₀ = J`
      refine ⟨a₀, ⟨ha₀J, hkill a₀ ⟨ha₀J, fun s hs => ?_⟩⟩, ha₀U⟩
      have hs' : s ∈ U := by
        have := hspec [s] (by simp [← hlen]) (by simpa using hs)
        simpa using this
      exact U.mul_mem_left _ _ hs'
    · have hwJ : (x :: t).prod ∈ J :=
        list_prod_mem _ (List.cons_ne_nil x t) fun z hz => hS₀J (by simpa using hlS z hz)
      refine ⟨(x :: t).prod, ⟨hwJ, hkill _ ⟨hwJ, fun s hs => ?_⟩⟩, hlU⟩
      have := hspec ((x :: t) ++ [s]) (by simp [← hlen])
        (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact hlS z hz
          · simpa using (List.mem_singleton.mp hz) ▸ hs)
      rwa [List.prod_append, List.prod_singleton] at this

/-! ### The induction -/

/-- **Herstein–Small 1966, Theorem 1** (mirrored, relative form): a multilinear identity with
`c_1 = 1` holding on `J`, local nilpotence of `J`, and DCC on relative left annihilators modulo
`K` give `J^{n+1} ⊆ K` for some `n`. -/
theorem exists_PJ_subset {d : ℕ} {c : Equiv.Perm (Fin d) → ℤ} (hc : c 1 = 1)
    (hid : ∀ V : Fin d → A, ∑ σ, c σ • (List.ofFn fun i => V (σ i)).prod = 0)
    (hloc : LocNil J) {K : TwoSidedIdeal A} (hdcc : DccL J K) : ∃ n, PJ J n ⊆ K := by
  classical
  have key : ∀ m (hm : m ≤ d) (K : TwoSidedIdeal A), DccL J K →
      (∀ V : Fin d → A, (∀ i, V i ∈ J) → partialPI c m hm V ∈ K) → ∃ n, PJ J n ⊆ K := by
    intro m
    induction m with
    | zero =>
      intro hm K _ h
      refine ⟨0, fun x hx => ?_⟩
      have h0 := h (fun _ => 0) fun _ => J.zero_mem
      simp only [partialPI] at h0
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))] at h0
      · have h1 : (1 : A) ∈ K := by simpa [hc] using h0
        simpa using K.mul_mem_left x 1 h1
      · intro σ hσ h1
        exact absurd (Equiv.ext fun i => mem_fixAbove.mp hσ i (Nat.zero_le _)) h1
      · intro h1
        exact absurd (mem_fixAbove.mpr fun _ _ => rfl) h1
    | succ m ih =>
      intro hm K hdcc h
      have hacc := accR_of_dccL hdcc
      -- step 1: the chain `T_k` stabilizes
      obtain ⟨s₀, hs₀mem, hmax⟩ := hacc.has_min
        {s : Rfam J K | ∃ k, s.val = RA J K (PJ J k)}
        ⟨⟨RA J K (PJ J 0), PJ J 0, PJ_subset 0, rfl⟩, 0, rfl⟩
      obtain ⟨k, hk⟩ := hs₀mem
      have hTmono : RA J K (PJ J k) ⊆ RA J K (PJ J (k + 1)) := by
        rintro a ⟨haJ, ha⟩
        refine ⟨haJ, ?_⟩
        rintro _ ⟨x, -, q, hq, rfl⟩
        rw [mul_assoc]
        exact K.mul_mem_left _ _ (ha q hq)
      have hTstab : RA J K (PJ J (k + 1)) ⊆ RA J K (PJ J k) := by
        by_contra hc'
        refine hmax ⟨RA J K (PJ J (k + 1)), PJ J (k + 1), PJ_subset _, rfl⟩ ⟨k + 1, rfl⟩ ?_
        change s₀.val ⊂ RA J K (PJ J (k + 1))
        rw [hk]
        exact hTmono.ssubset_of_not_subset hc'
      set U := Uid J K k with hU
      have hKU : ∀ a ∈ J, a ∈ K → a ∈ U := fun a haJ haK =>
        mem_Uid.mpr ⟨haJ, fun p _ => K.mul_mem_left p a haK⟩
      have hfaith : ∀ a ∈ J, (∀ z ∈ J, z * a ∈ U) → a ∈ U := by
        intro a haJ ha
        refine mem_Uid.mpr (hTstab ⟨haJ, fun p hp => ?_⟩)
        obtain ⟨q, hq, z, hz, rfl⟩ := PJ_unsnoc k p hp
        rw [mul_assoc]
        exact (mem_Uid.mp (ha z hz)).2 q hq
      have haccU : AccR J U := by
        refine accR_mono hacc ?_
        rintro _ ⟨X, hX, rfl⟩
        refine ⟨{w | ∃ p ∈ PJ J k, ∃ x ∈ X, w = p * x}, ?_, ?_⟩
        · rintro _ ⟨p, hp, x, -, rfl⟩
          exact J.mul_mem_right p x (PJ_subset k hp)
        · ext a
          constructor
          · rintro ⟨haJ, ha⟩
            refine ⟨haJ, ?_⟩
            rintro _ ⟨p, hp, x, hx, rfl⟩
            rw [mul_assoc]
            exact (mem_Uid.mp (ha x hx)).2 p hp
          · rintro ⟨haJ, ha⟩
            refine ⟨haJ, fun x hx => mem_Uid.mpr ⟨J.mul_mem_left x a haJ, fun p hp => ?_⟩⟩
            rw [← mul_assoc]
            exact ha _ ⟨p, hp, x, hx, rfl⟩
      have hdccU : DccL J U := dccL_of_accR haccU
      by_cases hJU : ∀ a ∈ J, a ∈ U
      · refine ⟨k + 1, fun p hp => ?_⟩
        obtain ⟨q, hq, z, hz, rfl⟩ := PJ_unsnoc k p hp
        exact (mem_Uid.mp (hJU z hz)).2 q hq
      exfalso
      -- step 2: some `y ∈ J ∖ U` with `y J ⊆ U`
      obtain ⟨y, hyAnn, hyU⟩ := exists_mem_Ann hdccU hloc hJU
      -- step 3: peel and induct
      have hdccV : DccL J (Vid J U) := by
        refine dccL_mono hdccU ?_
        rintro _ ⟨X, hX, rfl⟩
        refine ⟨{w | ∃ x ∈ X, ∃ y ∈ Ann J U, w = x * y}, ?_, ?_⟩
        · rintro _ ⟨x, hx, y, -, rfl⟩
          exact J.mul_mem_right x y (hX hx)
        · ext a
          constructor
          · rintro ⟨haJ, ha⟩
            refine ⟨haJ, ?_⟩
            rintro _ ⟨x, hx, y, hy, rfl⟩
            rw [← mul_assoc]
            exact mem_Vid.mp (ha x hx) y hy
          · rintro ⟨haJ, ha⟩
            refine ⟨haJ, fun x hx => mem_Vid.mpr fun y hy => ?_⟩
            rw [mul_assoc]
            exact ha _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨n, hn⟩ := ih (Nat.le_of_succ_le hm) (Vid J U) hdccV
        (partialPI_mem_Vid hm fun V hV => hKU _ (partialPI_mem_J hm V hV) (h V hV))
      have hdown : ∀ j i, i + j = n → ∀ p ∈ PJ J i, p * y ∈ U := by
        intro j
        induction j with
        | zero =>
          intro i hi p hp
          rw [add_zero] at hi
          subst hi
          exact mem_Vid.mp (hn hp) y hyAnn
        | succ j ihj =>
          intro i hi p hp
          refine hfaith _ (J.mul_mem_right _ _ (PJ_subset i hp)) fun z hz => ?_
          rw [← mul_assoc]
          exact ihj (i + 1) (by omega) _ ⟨z, hz, p, hp, rfl⟩
      exact hyU (hfaith y hyAnn.1 fun z hz => hdown n 0 (by omega) z hz)
  refine key d le_rfl K hdcc fun V _ => ?_
  have h1 : fixAbove d d = Finset.univ :=
    Finset.filter_true_of_mem fun σ _ i hi => absurd i.isLt (by omega)
  simp only [partialPI, h1]
  convert K.zero_mem
  exact hid V

/-! ### Back to `R` -/

variable {R : Type u} [Ring R]

/-- ACC on left annihilators of `R` gives ACC on relative right annihilators (modulo `⊥`) of
any two-sided ideal of `Rᵐᵒᵖ`. -/
theorem accR_op (hacc : P_89.left R) (J : TwoSidedIdeal Rᵐᵒᵖ) : AccR J ⊥ := by
  refine ⟨fun x => ?_⟩
  by_contra hx
  obtain ⟨f, -, hf⟩ := not_acc_iff_exists_descending_chain.mp hx
  -- `hf n : (f n).1 ⊂ (f (n + 1)).1`
  let Y : ℕ → Set Rᵐᵒᵖ := fun n => LA J ⊥ (f n).val
  have hY : ∀ n, Y (n + 1) ⊆ Y n := fun n => LA_anti (hf n).subset
  obtain ⟨N, hN⟩ := hacc (fun n => {a : R | ∀ x ∈ {x : R | op x ∈ Y n}, a * x = 0})
    (fun n => ⟨_, rfl⟩) (fun n a ha x hx => ha x (hY n hx))
  apply (hf N).not_subset
  intro a ha
  have ha' := subset_RA_LA (K := ⊥) (mem_Rfam_subset (f (N + 1)).property) ha
  have hmem : a.unop ∈ {a : R | ∀ x ∈ {x : R | op x ∈ Y (N + 1)}, a * x = 0} := by
    intro x hx
    have := ha'.2 (op x) hx
    rw [TwoSidedIdeal.mem_bot] at this
    simpa using congrArg unop this
  have hmem' := hN hmem
  rw [← RA_LA_of_mem_Rfam (f N).property]
  refine ⟨ha'.1, fun y hy => ?_⟩
  rw [TwoSidedIdeal.mem_bot]
  have := hmem' y.unop (by simpa using hy)
  simpa using congrArg op this

/-- **Herstein–Small 1966, Theorem 1, for `J(R)`**: PI ∧ nil radical ∧ ACC on left annihilators
⟹ nilpotent radical. -/
theorem P_21_of_P_51_of_P_22_of_P_89_left (hpi : P_51 R) (hnil : P_22 R) (hacc : P_89.left R) :
    P_21 R := by
  classical
  set J : TwoSidedIdeal Rᵐᵒᵖ := (Ring.jacobson Rᵐᵒᵖ).toTwoSided with hJdef
  have hmemJ : ∀ x : R, op x ∈ J ↔ x ∈ Ring.jacobson R := fun x => by
    rw [hJdef, Ideal.mem_toTwoSided]
    exact TauCeti.Ring.op_mem_jacobson_mulOpposite_iff
  have hpi' : P_51 Rᵐᵒᵖ := P_51.symmetric hpi
  have hnil' : P_22 Rᵐᵒᵖ := P_22.symmetric hnil
  obtain ⟨d, c, hc, hid⟩ := P51.Regev.exists_perm_identity hpi'
  -- `J` lies in the prime radical, hence is locally nilpotent
  have hrad : ∀ x ∈ (J : Set Rᵐᵒᵖ), x ∈ primeRadical Rᵐᵒᵖ :=
    PISemiprimeNil.mem_primeRadical_of_mul_left_closed hpi'
      (fun a ha x => J.mul_mem_left x a ha)
      (fun a ha => hnil' a (by simpa [hJdef] using ha))
  have hloc : LocNil J := by
    intro S hS
    obtain ⟨q, hq⟩ := MarkovMaxPICore.exists_pow_eq_zero_of_subset_primeRadical S.finite_toSet
      fun x hx => hrad x (hS hx)
    refine ⟨q, fun l hl hlS => hq _ ?_⟩
    rw [← hl]
    exact MarkovMaxPICore.list_prod_mem_pow l fun x hx => hlS x hx
  obtain ⟨n, hn⟩ := exists_PJ_subset hc hid hloc (dccL_of_accR (accR_op hacc J))
  -- products of `n + 1` elements of `J(R)` vanish
  have hprod : ∀ (k : ℕ) (g : ℕ → R), (∀ i, g i ∈ Ring.jacobson R) →
      op (List.ofFn fun i : Fin (k + 1) => g i).prod ∈ PJ J k := by
    intro k
    induction k with
    | zero => intro g hg; simpa [PJ] using (hmemJ (g 0)).mpr (hg 0)
    | succ k ih =>
      intro g hg
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        op_mul]
      refine ⟨op (g (k + 1)), (hmemJ _).mpr (hg _), _, ?_, rfl⟩
      simpa using ih g hg
  have hT : IsLeftTNilpotent (Ring.jacobson R) := by
    refine isLeftTNilpotent_of_forall_ofFn fun g hg => ?_
    refine ⟨n, ?_⟩
    have : _ ∈ (⊥ : TwoSidedIdeal Rᵐᵒᵖ) := hn (hprod n g hg)
    rw [TwoSidedIdeal.mem_bot] at this
    exact op_injective (by simpa using this)
  exact FisherNil.isNilpotent_of_isLeftTNilpotent hacc (Ring.jacobson R) hT

end HSNilPI

open HSNilPI

/-- **T_100853**: PI ∧ nil radical ∧ ACC on left annihilators ⟹ nilpotent radical
(Herstein–Small 1966, Theorem 1). -/
@[dart_ring_theorem]
theorem T_100853 {R : Type u} [Ring R] : P_51 R ∧ P_22 R ∧ P_89.left R → P_21 R :=
  fun ⟨hpi, hnil, hacc⟩ => P_21_of_P_51_of_P_22_of_P_89_left hpi hnil hacc

/-- Mirror of `T_100853`: PI ∧ nil radical ∧ ACC on right annihilators ⟹ nilpotent radical. -/
theorem T_100853_right {R : Type u} [Ring R] : P_51 R ∧ P_22 R ∧ P_89.right R → P_21 R :=
  fun ⟨hpi, hnil, hacc⟩ => (SymmetricRingProperty.symmetric_iff R P_21).mpr
    (P_21_of_P_51_of_P_22_of_P_89_left (P_51.symmetric hpi) (P_22.symmetric hnil) hacc)

end DartLean
