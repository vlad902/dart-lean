module

public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingTheorems.T_388
public import DartLean.Slop.Socle.MaxRingFreeIdeal
public import DartLean.Slop.RingProperties.P_21.Def

@[expose] public section

/-! # The Jacobson radical of a Baer left max ring is nilpotent

Hamsher, *Commutative rings over which every module has a maximal submodule*,
Lemma 1, gives left T-nilpotence of the radical. If it is not nilpotent,
the annihilators of its powers form a strict chain. Baerness makes their successive
differences orthogonal idempotent layers. The Baer annihilators of the graphs of
adjacent arrows give an element of the ideal of zero-diagonal elements whose powers
escape successive powers of that ideal. The direct limit of cyclic quotients by
those powers is nonzero and has no simple quotient, contradicting the max property.

No published source for the full implication is known.
-/

namespace DartLean.BaerMax

/-! ## Nested idempotents from annihilators of ideal powers

A plateau in the annihilator chain allows indefinite right multiplication by
radical elements without entering the plateau, contrary to left T-nilpotence.
The annihilator generators can be chosen to commute with earlier generators.
An element whose diagonal entries are zero moves each layer into the sum of
the preceding layers, and each factor in a power of the ideal repeats this step.
-/

open MulOpposite

universe u

variable {R : Type u} [Ring R]

abbrev powerAnn (I : Ideal R) (n : ℕ) : Ideal R := leftAnnihilator (↑(I ^ n) : Set R)

theorem powerAnn_mono (I : Ideal R) [I.IsTwoSided] : Monotone (powerAnn I) :=
  fun _ _ h => leftAnnihilator_antitone (Ideal.pow_le_pow_right h)

theorem mul_mem_powerAnn {I : Ideal R} [I.IsTwoSided] {n : ℕ} {a b : R}
    (ha : a ∈ powerAnn I (n + 1)) (hb : b ∈ I) : a * b ∈ powerAnn I n := by
  intro c hc
  rw [mul_assoc]
  apply ha (b * c)
  change b * c ∈ I ^ (n + 1)
  rw [Ideal.IsTwoSided.pow_succ]
  exact Ideal.mul_mem_mul hb hc

theorem mem_powerAnn_succ {I : Ideal R} [I.IsTwoSided] {n : ℕ} {a : R}
    (ha : ∀ b ∈ I, a * b ∈ powerAnn I n) : a ∈ powerAnn I (n + 1) := by
  intro d hd
  change d ∈ I ^ (n + 1) at hd
  rw [Ideal.IsTwoSided.pow_succ] at hd
  refine Submodule.mul_induction_on hd (fun b hb c hc => ?_) (fun b c hb hc => ?_)
  · rw [← mul_assoc]; exact ha b hb c hc
  · rw [mul_add, hb, hc, add_zero]

theorem powerAnn_strict (hT : P_97.left R) (hn : ¬ IsNilpotent (Ring.jacobson R)) :
    StrictMono (powerAnn (Ring.jacobson R)) := by
  classical
  let I := Ring.jacobson R
  apply strictMono_nat_of_lt_succ
  intro n
  refine lt_of_le_of_ne (powerAnn_mono I (Nat.le_succ n)) ?_
  intro heq
  have h1 : (1 : R) ∉ powerAnn I n := by
    intro h
    apply hn
    refine ⟨n, le_bot_iff.mp ?_⟩
    intro x hx
    simpa using h x hx
  let S := {r : R // r ∉ powerAnn I n}
  have hstep (r : S) : ∃ b : R, b ∈ I ∧ (r : R) * b ∉ powerAnn I n := by
    by_contra hb
    push Not at hb
    have hm : r.val ∈ powerAnn I (n + 1) := mem_powerAnn_succ hb
    exact r.property (le_of_eq heq.symm hm)
  choose b hb hb' using hstep
  let p : ℕ → S := Nat.rec ⟨1, h1⟩ (fun _ r => ⟨r * b r, hb' r⟩)
  obtain ⟨k, hk⟩ := hT (fun i => b (p i)) (fun i => hb (p i))
  have hp (k : ℕ) : ((p (k + 1) : S) : R) =
      (List.ofFn (fun i : Fin (k + 1) => b (p i))).prod := by
    induction k with
    | zero => simp [p]
    | succ k ih =>
      rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
      change (p (k + 1) : R) * b (p (k + 1)) = _
      rw [ih]
      rfl
  exact (p (k + 1)).property (by rw [hp, hk]; exact Submodule.zero_mem _)

structure Flag (R : Type u) [Ring R] where
  e : ℕ → R
  nested : ∀ i j, i ≤ j → e i * e j = e i ∧ e j * e i = e i
  semicentral : ∀ i x, e i * x * e i = e i * x

private theorem next_generator {L M : Ideal R} (hLM : L ≤ M) {e f : R}
    (he : e * e = e) (hf : f * f = f) (hL : ∀ x, x ∈ L ↔ x * e = x)
    (hM : ∀ x, x ∈ M ↔ x * f = x) :
    ∃ g : R, g * g = g ∧ (∀ x, x ∈ M ↔ x * g = x) ∧ e * g = e ∧ g * e = e := by
  have hef : e * f = e := (hM e).mp (hLM ((hL e).mpr he))
  let g := f + e - f * e
  have hgf : g * f = g := by
    dsimp [g]
    rw [sub_mul, add_mul, hf, hef, mul_assoc, hef]
  have hfg : f * g = f := by
    dsimp [g]
    rw [mul_sub, mul_add, hf, ← mul_assoc, hf, add_sub_cancel_right]
  have hg : g * g = g :=
    calc g * g = (g * f) * g := congrArg (· * g) hgf.symm
      _ = g := by rw [mul_assoc, hfg, hgf]
  refine ⟨g, hg, fun x => ?_, ?_, ?_⟩
  · rw [hM]
    constructor
    · intro h
      calc x * g = (x * f) * g := congrArg (· * g) h.symm
        _ = x := by rw [mul_assoc, hfg, h]
    · intro h
      calc x * f = (x * g) * f := congrArg (· * f) h.symm
        _ = x := by rw [mul_assoc, hgf, h]
  · dsimp [g]
    rw [mul_sub, mul_add, hef, he, ← mul_assoc, hef, he, add_sub_cancel_right]
  · dsimp [g]
    rw [sub_mul, add_mul, he, mul_assoc, he, add_sub_cancel_left]

theorem exists_flag (hBaer : P_7 R) (I : Ideal R) [I.IsTwoSided] :
    ∃ F : Flag R, ∀ n x, x ∈ powerAnn I n ↔ x * F.e n = x := by
  classical
  have hgen (n : ℕ) : ∃ e : R, IsIdempotentElem e ∧ ∀ x, x ∈ powerAnn I n ↔ x * e = x := by
    obtain ⟨_, hC⟩ := hBaer (↑(I ^ n) : Set R)
    exact exists_isIdempotentElem_mem_iff_of_isCompl hC
  choose f hf hfg using hgen
  let E (n : ℕ) := {e : R // e * e = e ∧ ∀ x, x ∈ powerAnn I n ↔ x * e = x}
  have hg (n : ℕ) (e : E n) : ∃ g : R, g * g = g ∧
      (∀ x, x ∈ powerAnn I (n + 1) ↔ x * g = x) ∧
        (e : R) * g = (e : R) ∧ g * (e : R) = (e : R) :=
    next_generator (powerAnn_mono I (Nat.le_succ n)) e.property.1 (hf (n + 1)).eq
      e.property.2 (hfg (n + 1))
  choose g hgg hg hge heg using hg
  have e0 : ∀ x : R, x ∈ powerAnn I 0 ↔ x * 0 = x := by
    intro x
    simp only [mul_zero, eq_comm (a := (0 : R))]
    constructor
    · intro h
      simpa using h 1 (by simp [Submodule.pow_zero, Ideal.one_eq_top])
    · rintro rfl
      exact Submodule.zero_mem _
  let e : (n : ℕ) → E n := Nat.rec ⟨0, zero_mul 0, e0⟩ (fun n x => ⟨g n x, hgg n x, hg n x⟩)
  have he (n : ℕ) : (e n).val * (e n).val = (e n).val := (e n).property.1
  refine ⟨⟨fun n => (e n).val, ?_, ?_⟩, fun n => (e n).property.2⟩
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨he _, he _⟩
    | succ j hij ih =>
      have h := hge j (e j)
      have h' := heg j (e j)
      change (e j).val * (e (j + 1)).val = (e j).val at h
      change (e (j + 1)).val * (e j).val = (e j).val at h'
      constructor
      · calc
          (e i).val * (e (j + 1)).val = ((e i).val * (e j).val) * (e (j + 1)).val := by rw [ih.1]
          _ = (e i).val := by rw [mul_assoc, h, ih.1]
      · calc
          (e (j + 1)).val * (e i).val = (e (j + 1)).val * ((e j).val * (e i).val) := by rw [ih.2]
          _ = (e i).val := by rw [← mul_assoc, h', ih.2]
  · intro i x
    apply (e i).property.2 _ |>.mp
    intro y hy
    rw [mul_assoc]
    have hmem := (e i).property.2 _ |>.mpr (he i)
    exact hmem (x * y) (Ideal.mul_mem_left _ _ hy)

namespace Flag

variable (F : Flag R)

def layer (i : ℕ) : R := F.e (i + 1) - F.e i

theorem layer_add (i : ℕ) : F.layer i + F.e i = F.e (i + 1) := sub_add_cancel _ _

theorem layer_mul_e_of_le {i j : ℕ} (h : i < j) : F.layer i * F.e j = F.layer i := by
  simp only [layer, sub_mul, (F.nested (i + 1) j h).1, (F.nested i j h.le).1]

theorem e_mul_layer_of_le {i j : ℕ} (h : i < j) : F.e j * F.layer i = F.layer i := by
  simp only [layer, mul_sub, (F.nested (i + 1) j h).2, (F.nested i j h.le).2]

theorem layer_mul_e_of_ge {i j : ℕ} (h : j ≤ i) : F.layer i * F.e j = 0 := by
  simp only [layer, sub_mul, (F.nested j (i + 1) (by omega)).2, (F.nested j i h).2, sub_self]

theorem e_mul_layer_of_ge {i j : ℕ} (h : j ≤ i) : F.e j * F.layer i = 0 := by
  simp only [layer, mul_sub, (F.nested j (i + 1) (by omega)).1, (F.nested j i h).1, sub_self]

theorem layer_idem (i : ℕ) : F.layer i * F.layer i = F.layer i := by
  conv_lhs => arg 2; rw [layer]
  rw [mul_sub, F.layer_mul_e_of_le (Nat.lt_succ_self _),
    F.layer_mul_e_of_ge le_rfl, sub_zero]

theorem layer_orth {i j : ℕ} (h : i ≠ j) : F.layer i * F.layer j = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [show F.layer j = F.e (j + 1) - F.e j from rfl, mul_sub,
      F.layer_mul_e_of_le (by omega), F.layer_mul_e_of_le h, sub_self]
  · rw [show F.layer j = F.e (j + 1) - F.e j from rfl, mul_sub,
      F.layer_mul_e_of_ge h, F.layer_mul_e_of_ge h.le, sub_zero]

theorem layer_upper {i j : ℕ} (h : i < j) (x : R) : F.layer i * x * F.layer j = 0 := by
  calc
    F.layer i * x * F.layer j =
        F.layer i * (F.e (i + 1) * x * F.e (i + 1)) * F.layer j := by
      rw [F.semicentral, ← mul_assoc (F.layer i), F.layer_mul_e_of_le (Nat.lt_succ_self i)]
    _ = 0 := by
      rw [mul_assoc (F.layer i), mul_assoc, mul_assoc,
        F.e_mul_layer_of_ge h, mul_zero, mul_zero, mul_zero]

theorem e_mul_mul_layer_of_ge {i j : ℕ} (h : i ≤ j) (x : R) :
    F.e i * x * F.layer j = 0 := by
  calc
    F.e i * x * F.layer j = F.e i * x * F.e i * F.layer j := by rw [F.semicentral]
    _ = 0 := by rw [mul_assoc, F.e_mul_layer_of_ge h, mul_zero]

def diagonalKernel : Ideal R where
  carrier := {x | ∀ i, F.layer i * x * F.layer i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy i := by rw [mul_add, add_mul, hx i, hy i, add_zero]
  smul_mem' r x hx i := by
    change F.layer i * (r * x) * F.layer i = 0
    have key : F.layer i * r * F.e (i + 1) = F.layer i * r := by
      calc
        F.layer i * r * F.e (i + 1) =
            F.layer i * (F.e (i + 1) * r * F.e (i + 1)) := by
          rw [← mul_assoc, ← mul_assoc, F.layer_mul_e_of_le (Nat.lt_succ_self i)]
        _ = F.layer i * r := by
          rw [F.semicentral, ← mul_assoc, F.layer_mul_e_of_le (Nat.lt_succ_self i)]
    calc
      F.layer i * (r * x) * F.layer i =
          (F.layer i * r) * (F.e (i + 1) * x * F.layer i) := by
        calc
          F.layer i * (r * x) * F.layer i =
              (F.layer i * r) * x * F.layer i := by noncomm_ring
          _ = (F.layer i * r * F.e (i + 1)) * x * F.layer i := by rw [key]
          _ = _ := by noncomm_ring
      _ = 0 := by
        rw [← F.layer_add i, add_mul, add_mul, hx i, F.e_mul_mul_layer_of_ge le_rfl,
          add_zero, mul_zero]

theorem mem_diagonalKernel {x : R} : x ∈ F.diagonalKernel ↔
    ∀ i, F.layer i * x * F.layer i = 0 := Iff.rfl

theorem drops_of_mem {x : R} (hx : x ∈ F.diagonalKernel) (n : ℕ) :
    F.e (n + 1) * x * F.e n = F.e (n + 1) * x := by
  have he := F.semicentral (n + 1) x
  conv_lhs at he => rw [← F.layer_add n]
  rw [mul_add, F.layer_add] at he
  have hz : F.e (n + 1) * x * F.layer n = 0 := by
    rw [← F.layer_add n, add_mul, add_mul, F.mem_diagonalKernel.mp hx n,
      F.e_mul_mul_layer_of_ge le_rfl, add_zero]
  rwa [hz, zero_add] at he

instance diagonalKernel_twoSided : F.diagonalKernel.IsTwoSided := by
  constructor
  intro x r hx i
  have hdrop := F.drops_of_mem hx i
  have hz : F.layer i * x * F.e i = F.layer i * x := by
    have h := congrArg (F.layer i * ·) hdrop
    simpa only [← mul_assoc, F.layer_mul_e_of_le (Nat.lt_succ_self i)] using h
  calc
    F.layer i * (x * r) * F.layer i = (F.layer i * x * F.e i) * r * F.layer i := by
      rw [hz]; noncomm_ring
    _ = 0 := by
      rw [mul_assoc (F.layer i * x), mul_assoc (F.layer i * x),
        F.e_mul_mul_layer_of_ge le_rfl, mul_zero]

theorem pow_drops {x : R} {i k : ℕ} (hx : x ∈ F.diagonalKernel ^ k) :
    F.e (i + k) * x * F.e i = F.e (i + k) * x := by
  induction k generalizing x with
  | zero => simpa using F.semicentral i x
  | succ k ih =>
    rw [Ideal.IsTwoSided.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have hd := F.drops_of_mem ha (i + k)
      change F.e (i + (k + 1)) * a * F.e (i + k) = F.e (i + (k + 1)) * a at hd
      have hd' := ih hb
      calc
        F.e (i + (k + 1)) * (a * b) * F.e i =
            (F.e (i + (k + 1)) * a) * (F.e (i + k) * b * F.e i) := by
          calc
            F.e (i + (k + 1)) * (a * b) * F.e i =
                (F.e (i + (k + 1)) * a) * b * F.e i := by noncomm_ring
            _ = (F.e (i + (k + 1)) * a * F.e (i + k)) * b * F.e i := by rw [hd]
            _ = _ := by noncomm_ring
        _ = F.e (i + (k + 1)) * (a * b) := by
          rw [hd', ← mul_assoc, hd, mul_assoc]
    · simp only [mul_add, add_mul, ha, hb]

end Flag

end DartLean.BaerMax

namespace DartLean.BaerMax

/-! ## Gluing adjacent entries by Baer annihilators

First prescribe entries on a set of edges with disjoint endpoints. The right
annihilator of the target idempotents minus the arrows contains each source
idempotent plus its arrow. Subtract the projection onto the sources to clear
the diagonal, then multiply by that projection on the right to remove the
unprescribed adjacent entries. Apply this to even and odd source indices.
-/

open MulOpposite

universe u

variable {R : Type u} [Ring R]

private theorem exists_right_projection (hBaer : P_7 R) (X : Set R) :
    ∃ p : R, p * p = p ∧ ∀ x : R, (∀ a ∈ X, a * x = 0) ↔ p * x = x := by
  obtain ⟨_, hp⟩ := (P_7.symmetric hBaer) (op '' X)
  obtain ⟨p, hp, hpfix⟩ := exists_isIdempotentElem_mem_iff_of_isCompl hp
  refine ⟨p.unop, congrArg unop hp.eq, fun x => ?_⟩
  change (∀ a ∈ X, a * x = 0) ↔ (op x * p).unop = (op x).unop
  rw [unop_injective.eq_iff, ← hpfix]
  simp only [mem_leftAnnihilator]
  constructor
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact congrArg op (h b hb)
  · intro h a ha
    exact congrArg unop (h (op a) ⟨a, ha, rfl⟩)

namespace Flag

variable (F : Flag R)

private theorem eq_of_orthogonal (hBaer : P_7 R)
    (S : ℕ → Prop) [DecidablePred S] (hS : ∀ i, S i → ¬ S (i + 1))
    (c : ℕ → R) (hL : ∀ i, F.layer (i + 1) * c i = c i)
    (hR : ∀ i, c i * F.layer i = c i) :
    ∃ a : R, a ∈ F.diagonalKernel ∧
      ∀ i, F.layer (i + 1) * a * F.layer i = if S i then c i else 0 := by
  classical
  let d := F.layer
  let U (i : ℕ) := ¬ S i ∧ ∀ j, S j → j + 1 ≠ i
  let X : Set R := {w | (∃ i, S i ∧ w = d (i + 1) - c i) ∨ ∃ i, U i ∧ w = d i}
  obtain ⟨p, hp, hpfix⟩ := exists_right_projection hBaer X
  obtain ⟨s, hs, hsfix⟩ := exists_right_projection hBaer {w | ∃ i, ¬ S i ∧ w = d i}
  have hsrow (i : ℕ) (hi : ¬ S i) : d i * s = 0 :=
    (hsfix s).mpr hs _ ⟨i, hi, rfl⟩
  have hscol (i : ℕ) (hi : S i) : s * d i = d i := (hsfix _).mp (by
    rintro _ ⟨j, hj, rfl⟩
    exact F.layer_orth (fun h => hj (h ▸ hi)))
  have hpfix' (i : ℕ) (hi : S i) : p * (d i + c i) = d i + c i := (hpfix _).mp (by
    rintro _ (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · by_cases hji : j = i
      · subst j
        have hdi : d (i + 1) * d i = 0 := F.layer_orth (by omega)
        have hci : c i * c i = 0 := by
          calc
            c i * c i = (c i * d i) * (d (i + 1) * c i) := by rw [hR, hL]
            _ = 0 := by rw [mul_assoc, ← mul_assoc (d i), F.layer_orth (by omega), zero_mul,
              mul_zero]
        rw [sub_mul, mul_add, mul_add, hdi, hL, hR, hci, zero_add, add_zero, sub_self]
      · have ht : j + 1 ≠ i := fun h => hS j hj (h ▸ hi)
        have hz1 : d (j + 1) * d i = 0 := F.layer_orth ht
        have hz2 : d (j + 1) * c i = 0 := by
          rw [← hL i, ← mul_assoc, F.layer_orth (by omega), zero_mul]
        have hz3 : c j * d i = 0 := by
          rw [← hR j, mul_assoc, F.layer_orth hji, mul_zero]
        have hz4 : c j * c i = 0 := by
          calc c j * c i = (c j * d j) * (d (i + 1) * c i) := by rw [hR, hL]
            _ = c j * (d j * d (i + 1)) * c i := by noncomm_ring
            _ = 0 := by
              have hh : j ≠ i + 1 := fun h => hS i hi (h ▸ hj)
              rw [F.layer_orth hh, mul_zero, zero_mul]
        rw [sub_mul, mul_add, mul_add, hz1, hz2, hz3, hz4, add_zero, sub_self]
    · have hji : j ≠ i := fun h => hj.1 (h ▸ hi)
      have ht : j ≠ i + 1 := Ne.symm (hj.2 i hi)
      rw [mul_add, F.layer_orth hji, ← hL i, ← mul_assoc, F.layer_orth ht, zero_mul,
        add_zero])
  have hpedge (i : ℕ) (hi : S i) : d (i + 1) * p = c i * p := by
    have := (hpfix p).mpr hp _ (Or.inl ⟨i, hi, rfl⟩)
    rwa [sub_mul, sub_eq_zero] at this
  have hpdiag (i : ℕ) (hi : S i) : d i * p * d i = d i := by
    have hz : d i * p * c i = 0 := by
      rw [← hL i, ← mul_assoc, F.layer_upper (Nat.lt_succ_self _), zero_mul]
    have hh := congrArg (d i * ·) (hpfix' i hi)
    change d i * (p * (d i + c i)) = d i * (d i + c i) at hh
    simp only [mul_add, ← mul_assoc, hz, add_zero, F.layer_idem, d] at hh
    rw [← hL i, ← mul_assoc, F.layer_orth (by omega), zero_mul, add_zero] at hh
    exact hh
  have hzero (i : ℕ) (hi : ¬ S i) : d i * p * d i = 0 := by
    by_cases ht : ∃ j, S j ∧ j + 1 = i
    · obtain ⟨j, hj, rfl⟩ := ht
      calc
        d (j + 1) * p * d (j + 1) = ((c j * d j) * p) * d (j + 1) := by
          rw [hpedge j hj, hR]
        _ = c j * (d j * p * d (j + 1)) := by noncomm_ring
        _ = 0 := by rw [F.layer_upper (Nat.lt_succ_self _), mul_zero]
    · have hu : U i := ⟨hi, fun j hj heq => ht ⟨j, hj, heq⟩⟩
      rw [(hpfix p).mpr hp _ (Or.inr ⟨i, hu, rfl⟩), zero_mul]
  let b := p - s
  have hb : b ∈ F.diagonalKernel := by
    intro i
    change d i * (p - s) * d i = 0
    rw [mul_sub, sub_mul]
    by_cases hi : S i
    · rw [hpdiag i hi, mul_assoc, hscol i hi, F.layer_idem, sub_self]
    · rw [hzero i hi, hsrow i hi, zero_mul, sub_self]
  refine ⟨b * s, Ideal.mul_mem_right _ _ hb, ?_⟩
  intro i
  by_cases hi : S i
  · have hh : d (i + 1) * p * d i = c i := by
      calc
        d (i + 1) * p * d i = ((c i * d i) * p) * d i := by
          rw [hpedge i hi, hR]
        _ = c i * (d i * p * d i) := by noncomm_ring
        _ = c i := by rw [hpdiag i hi, hR]
    rw [ite_eq_left hi, ← mul_assoc, mul_assoc (d (i + 1) * b), hscol i hi]
    change d (i + 1) * (p - s) * d i = c i
    rw [mul_sub, sub_mul, hh, hsrow (i + 1) (hS i hi), zero_mul, sub_zero]
  · have hbs : d (i + 1) * b * F.e (i + 1) = d (i + 1) * b := by
      have hh := congrArg (d (i + 1) * ·) (F.drops_of_mem hb (i + 1))
      simpa only [← mul_assoc, F.layer_mul_e_of_le (Nat.lt_succ_self (i + 1)), d] using hh
    have hes : F.e (i + 1) * s * d i = 0 := by
      rw [← F.layer_add i, add_mul, add_mul, F.e_mul_mul_layer_of_ge le_rfl,
        hsrow i hi, zero_mul, add_zero]
    rw [ite_eq_right hi, ← mul_assoc, ← hbs, mul_assoc (d (i + 1) * b),
      mul_assoc (d (i + 1) * b), hes, mul_zero]

theorem glue_adjacent (hBaer : P_7 R) (c : ℕ → R)
    (hL : ∀ i, F.layer (i + 1) * c i = c i)
    (hR : ∀ i, c i * F.layer i = c i) :
    ∃ a ∈ F.diagonalKernel, ∀ i, F.layer (i + 1) * a * F.layer i = c i := by
  classical
  obtain ⟨x, hx, hx'⟩ := F.eq_of_orthogonal hBaer (fun i => i % 2 = 0)
    (fun i h h' => by omega) c hL hR
  obtain ⟨y, hy, hy'⟩ := F.eq_of_orthogonal hBaer (fun i => i % 2 = 1)
    (fun i h h' => by omega) c hL hR
  refine ⟨x + y, add_mem hx hy, fun i => ?_⟩
  rw [mul_add, add_mul, hx', hy']
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp [h]
  · simp [h]

end Flag

end DartLean.BaerMax

namespace DartLean.BaerMax

/-! ## Nonzero paths through consecutive annihilator layers

A nonzero product against a power of the ideal gives a path of adjacent
entries. Choose a nonzero path on each successive interval of lengths
`1, 2, 3, …` in the set of edges. After gluing these paths, the extreme
entry on an interval of length `k` is nonzero for the `k`-th power, while
every element of the next ideal power has zero in that entry.
-/

universe u

variable {R : Type u} [Ring R]

namespace Flag

variable (F : Flag R)

private def path (c : ℕ → R) (i : ℕ) : ℕ → R
  | 0 => 1
  | k + 1 => c (i + k) * path c i k

private theorem path_congr {c d : ℕ → R} (i k : ℕ)
    (h : ∀ j, i ≤ j → j < i + k → c j = d j) : path c i k = path d i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [path, path, h _ (by omega) (by omega), ih (fun j hj hj' => h j hj (by omega))]

private theorem path_split (c : ℕ → R) (i k : ℕ) :
    path c 0 (i + k) = path c i k * path c 0 i := by
  induction k with
  | zero => simp [path]
  | succ k ih => rw [Nat.add_succ, path, path, ih, zero_add, mul_assoc]

variable {I : Ideal R} [I.IsTwoSided]

private theorem exists_path (hF : ∀ n x, x ∈ powerAnn I n ↔ x * F.e n = x)
    (n : ℕ) {z : R} (hz : z * F.layer n = z) (hn : z ∉ powerAnn I n) :
    ∃ c : ℕ → R, (∀ i, F.layer (i + 1) * c i = c i) ∧
      (∀ i, c i * F.layer i = c i) ∧ z * path c 0 n ≠ 0 := by
  classical
  induction n generalizing z with
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, ?_⟩
    simpa [path] using show z ≠ 0 from fun h => hn (h ▸ Submodule.zero_mem _)
  | succ n ih =>
    have hz' : z ∈ powerAnn I (n + 2) := (hF _ _).mpr (calc
      z * F.e (n + 2) = (z * F.layer (n + 1)) * F.e (n + 2) := congrArg (· * _) hz.symm
      _ = z := by rw [mul_assoc, F.layer_mul_e_of_le (by omega), hz])
    have hx : ∃ x ∈ I, z * x ∉ powerAnn I n := by
      by_contra hx
      push Not at hx
      exact hn (mem_powerAnn_succ hx)
    obtain ⟨x, hx, hzx⟩ := hx
    let y := z * x * F.layer n
    have hy : y ∉ powerAnn I n := by
      intro hy
      have hmem : z * x * F.e n ∈ powerAnn I n := (hF n _).mpr (by
        rw [mul_assoc, (F.nested n n le_rfl).1])
      have hsum : y + z * x * F.e n = z * x := by
        rw [show y = z * x * F.layer n from rfl, ← mul_add, F.layer_add]
        exact (hF _ _).mp (mul_mem_powerAnn hz' hx)
      exact hzx (hsum ▸ add_mem hy hmem)
    have hyd : y * F.layer n = y := by dsimp [y]; rw [mul_assoc, F.layer_idem]
    obtain ⟨c, hcL, hcR, hcy⟩ := ih hyd hy
    let t := F.layer (n + 1) * x * F.layer n
    let b := Function.update c n t
    have hzt : z * t = y := by dsimp [t, y]; rw [← mul_assoc, ← mul_assoc, hz]
    refine ⟨b, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = n
      · subst i; simp only [b, Function.update_self, t, ← mul_assoc, F.layer_idem]
      · simpa only [b, Function.update_of_ne hi] using hcL i
    · intro i
      by_cases hi : i = n
      · subst i; simp only [b, Function.update_self, t, mul_assoc, F.layer_idem]
      · simpa only [b, Function.update_of_ne hi] using hcR i
    · rw [path, zero_add, show b n = t from Function.update_self .., ← mul_assoc, hzt,
        path_congr 0 n (c := b) (d := c) (fun j _ hj => Function.update_of_ne (by omega) ..)]
      exact hcy

private def blockStart : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockStart n + (n + 1)

private theorem blockStart_strict : StrictMono blockStart :=
  strictMono_nat_of_lt_succ (by intro n; simp [blockStart])

private theorem exists_arrows (hF : ∀ n x, x ∈ powerAnn I n ↔ x * F.e n = x)
    (hstrict : StrictMono (powerAnn I)) :
    ∃ c : ℕ → R, (∀ i, F.layer (i + 1) * c i = c i) ∧
      (∀ i, c i * F.layer i = c i) ∧
      ∀ k, path c (blockStart k) (k + 1) ≠ 0 := by
  classical
  have hd (n : ℕ) : F.layer n ∉ powerAnn I n := by
    intro hn
    have hz : F.layer n = 0 :=
      ((hF n _).mp hn).symm.trans (F.layer_mul_e_of_ge le_rfl)
    have he : F.e n = F.e (n + 1) := by simpa [hz] using F.layer_add n
    refine (hstrict (Nat.lt_succ_self n)).ne ?_
    ext x
    rw [hF, hF, he]
  have hblock (k : ℕ) : ∃ c : ℕ → R, (∀ i, F.layer (i + 1) * c i = c i) ∧
      (∀ i, c i * F.layer i = c i) ∧ path c (blockStart k) (k + 1) ≠ 0 := by
    obtain ⟨c, hL, hR, hne⟩ := F.exists_path hF (blockStart k + (k + 1))
      (F.layer_idem _) (hd _)
    refine ⟨c, hL, hR, fun hc => ?_⟩
    apply hne
    rw [path_split, hc, zero_mul, mul_zero]
  choose c hL hR hn using hblock
  let InBlock (i k : ℕ) := blockStart k ≤ i ∧ i < blockStart (k + 1)
  have hunique {i k l : ℕ} (hk : InBlock i k) (hl : InBlock i l) : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · exact False.elim (not_lt_of_ge (le_trans (blockStart_strict.monotone h) hl.1) hk.2)
    · exact h
    · exact False.elim (not_lt_of_ge (le_trans (blockStart_strict.monotone h) hk.1) hl.2)
  let a (i : ℕ) := if h : ∃ k, InBlock i k then c (Classical.choose h) i else 0
  refine ⟨a, fun i => ?_, fun i => ?_, fun k => ?_⟩
  · dsimp [a]; split <;> simp [hL]
  · dsimp [a]; split <;> simp [hR]
  · rw [path_congr (blockStart k) (k + 1) (c := a) (d := c k) (fun j hj hj' => ?_)]
    · exact hn k
    · have h : ∃ l, InBlock j l := ⟨k, hj, hj'⟩
      change (if h : ∃ l, InBlock j l then c (Classical.choose h) j else 0) = c k j
      rw [dite_eq_left h, hunique (Classical.choose_spec h) ⟨hj, hj'⟩]

private theorem path_eq_entry {a : R} (ha : a ∈ F.diagonalKernel)
    {c : ℕ → R} (hc : ∀ i, F.layer (i + 1) * a * F.layer i = c i)
    (i k : ℕ) (hk : k ≠ 0) :
    path c i k = F.layer (i + k) * a ^ k * F.layer i := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    cases k with
    | zero => simpa [path] using (hc i).symm
    | succ k =>
      have hz : F.e (i + (k + 1)) * a ^ (k + 1) * F.layer i = 0 := by
        have h := F.pow_drops (i := i) (Ideal.pow_mem_pow ha (k + 1))
        rw [← h, mul_assoc, F.e_mul_layer_of_ge le_rfl, mul_zero]
      have hfix : F.layer (i + (k + 1 + 1)) * a * F.e (i + (k + 1) + 1) =
          F.layer (i + (k + 1 + 1)) * a := by
        have h := congrArg (F.layer (i + (k + 1 + 1)) * ·)
          (F.drops_of_mem ha (i + (k + 1) + 1))
        simpa only [← mul_assoc, Nat.add_succ i (k + 1),
          F.layer_mul_e_of_le (Nat.lt_succ_self _)] using h
      rw [path, ← hc, ih (Nat.succ_ne_zero _),
        show a ^ (k + 1 + 1) = a * a ^ (k + 1) from pow_succ' a (k + 1)]
      calc
        (F.layer (i + (k + 1) + 1) * a * F.layer (i + (k + 1))) *
            (F.layer (i + (k + 1)) * a ^ (k + 1) * F.layer i) =
            (F.layer (i + (k + 1) + 1) * a) *
            (F.layer (i + (k + 1)) * a ^ (k + 1) * F.layer i +
             F.e (i + (k + 1)) * a ^ (k + 1) * F.layer i) := by
          rw [hz, add_zero]
          simp only [mul_assoc]
          rw [← mul_assoc (F.layer _) (F.layer _), F.layer_idem]
        _ = F.layer (i + (k + 1 + 1)) * (a * a ^ (k + 1)) * F.layer i := by
          rw [← add_mul, ← add_mul, F.layer_add]
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
          change (F.layer (i + (k + 1 + 1)) * a * F.e (i + (k + 1) + 1)) *
            a ^ (k + 1) * F.layer i = _
          rw [hfix]

theorem exists_pow_escape (hBaer : P_7 R)
    (hF : ∀ n x, x ∈ powerAnn I n ↔ x * F.e n = x)
    (hstrict : StrictMono (powerAnn I)) :
    ∃ a ∈ F.diagonalKernel, ∀ n, a ^ n ∉ F.diagonalKernel ^ (n + 1) := by
  obtain ⟨c, hL, hR, hpath⟩ := F.exists_arrows hF hstrict
  obtain ⟨a, ha, hc⟩ := F.glue_adjacent hBaer c hL hR
  have hesc (k : ℕ) : a ^ (k + 1) ∉ F.diagonalKernel ^ (k + 2) := by
    intro hk
    let i := blockStart k
    apply hpath k
    rw [F.path_eq_entry ha hc _ _ (Nat.succ_ne_zero _)]
    have h := F.pow_drops (i := i) hk
    have hp := congrArg (F.layer (i + (k + 1)) * ·) h
    have hp' : F.layer (i + (k + 1)) * a ^ (k + 1) * F.e i =
        F.layer (i + (k + 1)) * a ^ (k + 1) := by
      simpa only [← mul_assoc, Nat.add_succ i (k + 1),
        F.layer_mul_e_of_le (Nat.lt_succ_self _)] using hp
    change F.layer (i + (k + 1)) * a ^ (k + 1) * F.layer i = 0
    rw [← hp', mul_assoc, F.e_mul_layer_of_ge le_rfl, mul_zero]
  refine ⟨a, ha, fun n => ?_⟩
  cases n with
  | zero =>
    intro h
    apply hesc 0
    have hh : (1 : R) ∈ F.diagonalKernel := by
      simpa only [pow_zero, zero_add, Submodule.pow_one] using h
    have hab := Ideal.mul_mem_mul (I := F.diagonalKernel) (J := F.diagonalKernel)
      (r := a) (s := 1) ha hh
    change a ^ 1 ∈ F.diagonalKernel ^ (1 + 1)
    rw [pow_one, Ideal.IsTwoSided.pow_succ (n := 1), Submodule.pow_one]
    simpa only [mul_one] using hab
  | succ n => exact hesc n

end Flag

end DartLean.BaerMax

namespace DartLean

open BaerMax

universe u

variable {R : Type u} [Ring R]

/-- The powers of a two-sided ideal `D` form an abstract `D`-adic filtration for any `a ∈ D`
whose powers escape the next ideal power. -/
private theorem filt_pow {D : Ideal R} [D.IsTwoSided] {a : R} (ha : a ∈ D)
    (hpow : ∀ n : ℕ, a ^ n ∉ D ^ (n + 1)) :
    MaxRingPRU.Filt a (fun n => ((D ^ n : Ideal R) : Set R)) where
  zero_mem n := (D ^ n).zero_mem
  add_mem n _ _ hx hy := (D ^ n).add_mem hx hy
  mul_mem_left n r _ hx := (D ^ n).mul_mem_left r hx
  mul_mem_right n _ r hx := Ideal.mul_mem_right r (D ^ n) hx
  one_mem := by rw [SetLike.mem_coe, Submodule.pow_zero, Ideal.one_eq_top]; trivial
  mul_succ k _ _ hx hy := by
    rw [SetLike.mem_coe, Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hx hy
  succ_mul k _ _ hy hx := by
    rw [SetLike.mem_coe, Ideal.IsTwoSided.pow_succ]
    rw [SetLike.mem_coe, Submodule.pow_one] at hy
    exact Ideal.mul_mem_mul hy hx
  mem_one := by rw [SetLike.mem_coe, Submodule.pow_one]; exact ha
  pow_not_mem := hpow

/-- A Baer left max ring has nilpotent Jacobson radical. -/
@[dart_ring_theorem]
theorem T_101780 : P_7 R ∧ P_148.left R → P_21 R := by
  rintro ⟨hBaer, hMax⟩
  change IsNilpotent (Ring.jacobson R)
  by_contra hn
  obtain ⟨F, hF⟩ := exists_flag hBaer (Ring.jacobson R)
  obtain ⟨a, ha, hp⟩ := F.exists_pow_escape hBaer hF (powerAnn_strict (T_388_mirror hMax) hn)
  exact MaxRingPRU.false_of_left (filt_pow ha hp) hMax

/-- A Baer right max ring has nilpotent Jacobson radical. -/
theorem T_101780_mirror : P_7 R ∧ P_148.right R → P_21 R :=
  fun ⟨hBaer, hMax⟩ => (SymmetricRingProperty.symmetric_iff R P_21).mpr
    (T_101780 (R := Rᵐᵒᵖ) ⟨P_7.symmetric hBaer, hMax⟩)

end DartLean

namespace DartLean.BaerMax

universe u

variable {R : Type u} [Ring R]

namespace Flag

variable (F : Flag R) {I : Ideal R} [I.IsTwoSided]

/-- The glued element of `exists_pow_escape`, with the nonzero extreme entries of its powers
recorded explicitly: for each `k` some entry `layer (i + (k+1)) * a ^ (k+1) * layer i` is nonzero. -/
theorem exists_pow_entry (hBaer : P_7 R)
    (hF : ∀ n x, x ∈ powerAnn I n ↔ x * F.e n = x)
    (hstrict : StrictMono (powerAnn I)) :
    ∃ a ∈ F.diagonalKernel, ∀ k : ℕ, ∃ i : ℕ,
      F.layer (i + (k + 1)) * a ^ (k + 1) * F.layer i ≠ 0 := by
  obtain ⟨c, hL, hR, hpath⟩ := F.exists_arrows hF hstrict
  obtain ⟨a, ha, hc⟩ := F.glue_adjacent hBaer c hL hR
  refine ⟨a, ha, fun k => ⟨blockStart k, ?_⟩⟩
  rw [← F.path_eq_entry ha hc _ _ (Nat.succ_ne_zero _)]
  exact hpath k

end Flag

end DartLean.BaerMax
