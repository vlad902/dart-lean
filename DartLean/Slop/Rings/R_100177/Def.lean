module

public import DartLean.Slop.RingProperties.P_106.Meta
public import DartLean.Slop.RingProperties.P_106.Def
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraF2CentralInvolution
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # A localization of `∏ 𝔽₂` that is not Ikeda–Nakayama

`B = ∏_{2^{<ω}} 𝔽₂`, indexed by the nodes `List Bool` of the full binary tree, is a product of
domains, hence an Ikeda–Nakayama ring (`MP_6_P_106`). Localizing at the indicators of cofinite
sets gives `T = B[S⁻¹] ≅ P(2^{<ω})/fin`, and `T` is **not** Ikeda–Nakayama.

For a branch `x : ℕ → Bool` let `[x] ∈ T` be the class of the indicator of its set of prefixes;
distinct branches have only finitely many common prefixes, so `[x][y] = 0` for `x ≠ y`. Split the
branches into `X` (eventually `false`, a countable dense set) and `Y` (the rest), and put
`C = ([y] : y ∈ Y)` and `D = {t | t [y] = 0 for all y ∈ Y} ∋ [x]` (`x ∈ X`). Then `D ⊓ C = 0`
(`T` is Boolean), so `1` right-annihilates `D ⊓ C`. If `1 = b + c` with `b ∈ ann D`,
`c ∈ ann C` and `b = [f]`, then every branch in `X` eventually leaves `f` and every branch in `Y`
eventually stays in `f`. That is impossible: grow a branch `y` by alternately appending a `true`
and then enough `false`s to reach a node outside `f` (possible since that "then all `false`"
branch lies in `X`). The limit has infinitely many `true`s, so `y ∈ Y`, yet infinitely many of
its prefixes lie outside `f`. (This is the Baire-category argument "a countable dense set is not
`G_δ`" in disguise.) -/

universe u

namespace DartLean

namespace R_100177

/-- The base ring `∏_{2^{<ω}} 𝔽₂`, lifted to universe `u`. -/
abbrev B : Type u := ULift.{u} (List Bool → ZMod 2)

/-- The support of an element of `B`. -/
def supp (b : B.{u}) : Set (List Bool) := {i | b.down i ≠ 0}

theorem B_idem (b : B.{u}) : b * b = b := by
  ext i; exact DartLean.GroupAlgebraF2.sq_mul_self _

/-- The indicators of cofinite sets. -/
def S : Submonoid B.{u} where
  carrier := {s | {i | s.down i ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine (ha.union hb).subset fun i hi => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])

/-- The localization `T = B[S⁻¹] ≅ P(2^{<ω})/fin`. -/
abbrev T : Type u := Localization S.{u}

theorem algebraMap_eq_zero_iff (b : B.{u}) :
    algebraMap B T b = 0 ↔ (supp b).Finite := by
  rw [IsLocalization.map_eq_zero_iff S.{u} T]
  constructor
  · rintro ⟨⟨m, hm⟩, hmb⟩
    refine (show Set.Finite {i | m.down i ≠ 1} from hm).subset fun i hi => ?_
    intro h1
    have := congrArg (fun x : B => x.down i) hmb
    simp only [ULift.mul_down, Pi.mul_apply, h1, one_mul, ULift.zero_down, Pi.zero_apply] at this
    exact hi this
  · intro hb
    refine ⟨⟨ULift.up fun i => if b.down i = 0 then 1 else 0, hb.subset fun i hi => ?_⟩, ?_⟩
    · intro h0
      simp [h0] at hi
    · ext i
      simp only [ULift.mul_down, Pi.mul_apply, ULift.zero_down, Pi.zero_apply]
      split_ifs with h <;> simp [h]

theorem algebraMap_eq_iff (a b : B.{u}) :
    algebraMap B T a = algebraMap B T b ↔ (supp (a - b)).Finite := by
  rw [← algebraMap_eq_zero_iff, map_sub, sub_eq_zero]

theorem algebraMap_S (s : S.{u}) : algebraMap B T (s : B) = 1 := by
  rw [← map_one (algebraMap B T), algebraMap_eq_iff]
  refine (show Set.Finite {i | (s : B).down i ≠ 1} from s.property).subset fun i hi h => hi ?_
  simp only [supp, Set.mem_ofPred_eq, ULift.sub_down, Pi.sub_apply, ULift.one_down,
    Pi.one_apply] at hi ⊢
  rw [h, sub_self]

theorem algebraMap_surjective : Function.Surjective (algebraMap B.{u} T) := by
  intro t
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective S.{u} t
  refine ⟨x, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, algebraMap_S, mul_one]

theorem T_idem (t : T.{u}) : t * t = t := by
  obtain ⟨b, rfl⟩ := algebraMap_surjective t
  rw [← map_mul, B_idem]

/-! ### Branches of the binary tree -/

/-- The length-`n` prefix of a branch `x`. -/
def pre (x : ℕ → Bool) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => x i

theorem length_pre (x : ℕ → Bool) (n : ℕ) : (pre x n).length = n := List.length_ofFn

theorem pre_eq_pre {x y : ℕ → Bool} {n : ℕ} : pre x n = pre y n ↔ ∀ i < n, x i = y i := by
  simp only [pre, List.ofFn_inj, funext_iff, Fin.forall_iff]

theorem pre_injective (x : ℕ → Bool) : Function.Injective (pre x) := fun a b h => by
  simpa [length_pre] using congrArg List.length h

/-- The indicator of the set of prefixes of the branch `x`. -/
def br (x : ℕ → Bool) : B.{u} := ULift.up fun s => if s = pre x s.length then 1 else 0

theorem br_pre (x : ℕ → Bool) (n : ℕ) : (br.{u} x).down (pre x n) = 1 := by
  simp [br, length_pre]

/-- A branch is *eventually `false`*. -/
def EvFalse (x : ℕ → Bool) : Prop := ∃ N, ∀ n ≥ N, x n = false

/-- Distinct branches share only finitely many prefixes. -/
theorem supp_br_mul_br_finite {x y : ℕ → Bool} (hxy : x ≠ y) :
    (supp (br.{u} x * br y)).Finite := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
  refine ((Set.finite_Iic k).image (pre x)).subset fun s hs => ?_
  simp only [supp, br, Set.mem_ofPred_eq, ULift.mul_down, Pi.mul_apply] at hs
  split_ifs at hs with h1 h2 <;> simp at hs
  refine ⟨s.length, ?_, h1.symm⟩
  by_contra hlt
  exact hk (pre_eq_pre.mp (h1.symm.trans h2) k (by simpa using hlt))

theorem finite_of_supp_br_mul {x : ℕ → Bool} {f : B.{u}} (h : (supp (br x * f)).Finite) :
    {n | f.down (pre x n) ≠ 0}.Finite :=
  (h.preimage (pre_injective x).injOn).subset fun n hn => by
    simpa [supp, br_pre] using hn

theorem not_supp_br_finite (x : ℕ → Bool) : ¬ (supp (br.{u} x)).Finite := fun h =>
  Set.infinite_univ (α := ℕ) <| (h.preimage (pre_injective x).injOn).subset fun n _ => by
    simp [supp, br_pre]

instance : Nontrivial T.{u} := by
  refine nontrivial_of_ne (algebraMap B T (br fun _ => false)) 0 ?_
  rw [Ne, algebraMap_eq_zero_iff]
  exact not_supp_br_finite _

/-! ### The diagonal construction -/

section Diagonal

variable (P : List Bool → Prop)

open Classical in
/-- A threshold after which `P` holds along the prefixes of `x`, if there is one. -/
noncomputable def thr (x : ℕ → Bool) : ℕ :=
  if h : ∃ N, ∀ n ≥ N, P (pre x n) then Classical.choose h else 0

/-- One stage: jump past the threshold (and past the last stage), and put a `true` there. -/
noncomputable def step (st : (ℕ → Bool) × ℕ) : (ℕ → Bool) × ℕ :=
  (Function.update st.1 (max (thr P st.1) (st.2 + 1)) true, max (thr P st.1) (st.2 + 1))

/-- The stages. -/
noncomputable def st (k : ℕ) : (ℕ → Bool) × ℕ := (step P)^[k] (fun _ => false, 0)

theorem st_succ (k : ℕ) : st P (k + 1) = step P (st P k) :=
  Function.iterate_succ_apply' _ _ _

theorem st_snd_lt (k : ℕ) : (st P k).2 < (st P (k + 1)).2 := by
  rw [st_succ]; simp only [step]; omega

theorem st_snd_mono {k j : ℕ} (h : k ≤ j) : (st P k).2 ≤ (st P j).2 :=
  (strictMono_nat_of_lt_succ (st_snd_lt P)).monotone h

theorem le_st_snd (k : ℕ) : k ≤ (st P k).2 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => have := st_snd_lt P k; omega

theorem st_fst_eq_false (k : ℕ) : ∀ i, (st P k).2 < i → (st P k).1 i = false := by
  induction k with
  | zero => intro i _; simp [st]
  | succ k ih =>
    intro i hi
    have hlt := st_snd_lt P k
    rw [st_succ] at hi ⊢
    simp only [step] at hi ⊢
    rw [Function.update_of_ne (by omega)]
    exact ih i (by omega)

theorem evFalse_st (k : ℕ) : EvFalse (st P k).1 :=
  ⟨(st P k).2 + 1, fun i hi => st_fst_eq_false P k i (by omega)⟩

theorem st_fst_succ_of_lt (k i : ℕ) (hi : i < (st P (k + 1)).2) :
    (st P (k + 1)).1 i = (st P k).1 i := by
  rw [st_succ] at hi ⊢
  simp only [step] at hi ⊢
  exact Function.update_of_ne (by omega) _ _

theorem st_fst_succ_self (k : ℕ) : (st P (k + 1)).1 (st P (k + 1)).2 = true := by
  rw [st_succ]; simp [step]

theorem st_fst_stable (k m i : ℕ) (hi : i ≤ (st P k).2) : (st P (k + m)).1 i = (st P k).1 i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, st_fst_succ_of_lt P _ _ ?_, ih]
    have := st_snd_mono P (Nat.le_add_right k m)
    have := st_snd_lt P (k + m)
    omega

/-- The limit branch. -/
noncomputable def lim (i : ℕ) : Bool := (st P (i + 1)).1 i

theorem lim_eq (k i : ℕ) (hi : i ≤ (st P k).2) : lim P i = (st P k).1 i := by
  have hi1 : i ≤ (st P (i + 1)).2 := by have := le_st_snd P (i + 1); omega
  rcases le_total k (i + 1) with h | h
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
    unfold lim
    rw [hm]
    exact st_fst_stable P k m i hi
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (st_fst_stable P (i + 1) m i hi1).symm

/-- **Diagonalization.** If `P` eventually holds along every eventually-`false` branch, then
some branch that is *not* eventually `false` meets `P` infinitely often. -/
theorem exists_branch (hX : ∀ x, EvFalse x → ∃ N, ∀ n ≥ N, P (pre x n)) :
    ∃ y, ¬ EvFalse y ∧ ∀ N, ∃ n ≥ N, P (pre y n) := by
  refine ⟨lim P, ?_, fun N => ⟨(st P (N + 1)).2, ?_, ?_⟩⟩
  · rintro ⟨N, hN⟩
    have h1 := hN (st P (N + 1)).2 (by have := le_st_snd P (N + 1); omega)
    rw [lim_eq P (N + 1) _ le_rfl, st_fst_succ_self] at h1
    exact Bool.noConfusion h1
  · have := le_st_snd P (N + 1); omega
  · have hpre : pre (lim P) (st P (N + 1)).2 = pre (st P N).1 (st P (N + 1)).2 :=
      pre_eq_pre.mpr fun i hi => by
        rw [lim_eq P (N + 1) i hi.le, st_fst_succ_of_lt P N i hi]
    rw [hpre]
    have hex := hX _ (evFalse_st P N)
    have hthr : thr P (st P N).1 ≤ (st P (N + 1)).2 := by
      rw [st_succ]; simp only [step]; omega
    simp only [thr, hex, ↓reduceDIte] at hthr
    exact Classical.choose_spec hex _ hthr

end Diagonal

/-! ### The main results -/

/-- **`T = B[S⁻¹]` is not Ikeda–Nakayama.** -/
theorem not_P_106_T : ¬ P_106.left T.{u} := by
  intro hIN
  let C : Ideal T.{u} :=
    Ideal.span (Set.range fun y : {y : ℕ → Bool // ¬ EvFalse y} => algebraMap B T (br y.val))
  let D : Ideal T.{u} :=
    { carrier := {t | ∀ y : ℕ → Bool, ¬ EvFalse y → t * algebraMap B T (br y) = 0}
      add_mem' := fun {a b} ha hb y hy => by
        rw [add_mul, ha y hy, hb y hy, add_zero]
      zero_mem' := fun y _ => zero_mul _
      smul_mem' := fun c t ht y hy => by
        rw [smul_eq_mul, mul_assoc, ht y hy, mul_zero] }
  have hDC : ∀ t ∈ D ⊓ C, t * 1 = 0 := by
    intro t ht
    rw [Submodule.mem_inf] at ht
    have key : ∀ z ∈ C, t * z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨⟨y, hy⟩, rfl⟩ := hz
        exact ht.1 y hy
      | zero => exact mul_zero _
      | add a b _ _ ha hb => rw [mul_add, ha, hb, add_zero]
      | smul a z _ hz => rw [smul_eq_mul, mul_left_comm, hz, mul_zero]
    rw [mul_one, ← T_idem t]
    exact key t ht.2
  obtain ⟨b, c, hb, hc, hbc⟩ := (hIN D C 1).mp hDC
  obtain ⟨f, rfl⟩ := algebraMap_surjective b
  have hc' : c = algebraMap B T (1 - f) := by
    rw [map_sub, map_one, hbc]; ring
  -- eventually-`false` branches eventually leave `f`
  have hX : ∀ x, EvFalse x → ∃ N, ∀ n ≥ N, f.down (pre x n) = 0 := by
    intro x hx
    have hmem : algebraMap B T (br x) ∈ D := by
      intro y hy
      rw [← map_mul, algebraMap_eq_zero_iff]
      exact supp_br_mul_br_finite fun h => hy (h ▸ hx)
    have h0 := hb _ hmem
    rw [← map_mul, algebraMap_eq_zero_iff] at h0
    obtain ⟨N, hN⟩ := (finite_of_supp_br_mul h0).bddAbove
    refine ⟨N + 1, fun n hn => ?_⟩
    by_contra hne
    have := hN hne
    omega
  obtain ⟨y, hy, hinf⟩ := exists_branch (fun s => f.down s = 0) hX
  -- ... while the other branches eventually stay in `f`
  have h0 := hc _ (Ideal.subset_span ⟨⟨y, hy⟩, rfl⟩)
  rw [hc', ← map_mul, algebraMap_eq_zero_iff] at h0
  obtain ⟨M, hM⟩ := (finite_of_supp_br_mul h0).bddAbove
  obtain ⟨n, hn, hfn⟩ := hinf (M + 1)
  have : n ≤ M := hM (show (1 - f).down (pre y n) ≠ 0 by
    simp only [ULift.sub_down, ULift.one_down, Pi.sub_apply, Pi.one_apply]
    rw [show f.down (pre y n) = 0 from hfn, sub_zero]
    exact one_ne_zero)
  omega

/-- `B` is Ikeda–Nakayama: a product of domains (`MP_6_P_106`). -/
theorem P_106_B : P_106.left B.{u} :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  P_106.ulift_iff.mpr (MP_6_P_106 (fun _ : List Bool => ZMod 2) fun _ => P_106_of_isDomain _)

end R_100177

end DartLean
