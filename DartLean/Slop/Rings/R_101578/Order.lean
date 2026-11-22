module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.Interval.Set.OrderIso
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.Set.Finite.Range
public import DartLean.Slop.Rings.R_101578.OrderTame

@[expose] public section

/-! # The rigid order `X` and the tame semigroup `𝒞` of R_101578

* `qOdd q` (`q.den` odd) splits `ℚ = Q₁ ⊔ Q₂` into two dense sets (`exists_qOdd_btwn`).
* `X = Σ_{q ∈ ℚ} B_q` (ordered sum): `B_q` is one point for `q ∈ Q₁` and a chain of
  `encode q + 2 ≥ 2` points for `q ∈ Q₂`, so block sizes are injective on `Q₂`. Modelled as the
  pairs `(q, i)` with `i < bsize q` inside `ℚ ×ₗ ℕ`.
* `X.rigid`: the only strictly monotone surjection `X → X` is the identity.
* `C` (`𝒞`): the strictly monotone maps `X → X` whose image is a tame set with open end
  gaps (`IsTameSet`, see `OrderTame.lean`). It is closed under composition (`C.comp`);
  its elements are injective and not surjective; and (**T**) two elements with the same image are
  equal (`C.eq_of_range_eq`).

**Prior art.** B. Dushnik, E. W. Miller, *Concerning similarity transformations of linearly ordered
sets*, Bull. Amer. Math. Soc. 46 (1940) 322–326: every countably infinite linear order embeds
properly into itself, and there is an (uncountable) dense suborder of `ℝ` with no non-identity
order-automorphism. So a countable order can only be rigid for automorphisms, which is the rigidity
used here (`X.rigid`), and proper self-embeddings (the elements of `𝒞`) always exist. The tame
semigroup `𝒞` and Lemmas A, E, GEL are new to this construction.
-/

namespace DartLean

namespace R_101578

open Set

/-! ### Two dense colour classes of `ℚ` -/

/-- The colour of `q ∈ ℚ`: `true` (the set `Q₁`) iff the denominator is odd. -/
def qOdd (q : ℚ) : Bool := decide (Odd q.den)

theorem qOdd_zero : qOdd 0 = true := by simp [qOdd]

theorem exists_odd_den_btwn {a b : ℚ} (h : a < b) : ∃ q, a < q ∧ q < b ∧ Odd q.den := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (by norm_num : (1 : ℚ) < 3)
  have hba : 0 < b - a := sub_pos.mpr h
  set N : ℚ := 3 ^ k with hN
  have hN0 : 0 < N := by positivity
  set m : ℤ := Int.floor (a * N : ℚ) + 1
  refine ⟨m / N, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hN0]; push_cast [m]; exact Int.lt_floor_add_one (a * N)
  · rw [div_lt_iff₀ hN0]
    have h1 : (m : ℚ) ≤ a * N + 1 := by
      have := Int.floor_le (a * N); push_cast [m]; linarith
    have h2 : 1 < (b - a) * N := by
      rw [div_lt_iff₀ hba] at hk; linarith
    linarith
  · have hd : ((m : ℚ) / N).den ∣ 3 ^ k := by
      have : (m : ℚ) / N = (m : ℚ) * ((3 ^ k : ℕ) : ℚ)⁻¹ := by
        rw [div_eq_mul_inv, hN]; push_cast; rfl
      rw [this]
      refine (Rat.mul_den_dvd _ _).trans ?_
      rw [Rat.den_intCast, one_mul, Rat.inv_natCast_den_of_pos (by positivity)]
    exact Odd.of_dvd_nat (Odd.pow (by decide)) hd

theorem exists_even_den_btwn {a b : ℚ} (h : a < b) : ∃ q, a < q ∧ q < b ∧ ¬Odd q.den := by
  have hm : a < (a + b) / 2 := by linarith
  obtain ⟨q, hq1, hq2, hq⟩ := exists_odd_den_btwn hm
  have hba : 0 < b - a := sub_pos.mpr h
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 / (b - a)) (by norm_num : (1 : ℚ) < 2)
  set ε : ℚ := ((2 ^ (j + 1) : ℕ) : ℚ)⁻¹
  have hε0 : 0 < ε := by positivity
  have hε : ε < (b - a) / 2 := by
    have h2 : (2 : ℚ) ^ j < 2 ^ (j + 1) := pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self j)
    have : ε = 1 / (2 : ℚ) ^ (j + 1) := by simp [ε]
    rw [this, div_lt_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hba] at hj
    nlinarith
  refine ⟨q + ε, by linarith, by linarith, fun hodd => ?_⟩
  have hd : ε.den ∣ (q + ε).den * q.den := by
    have := Rat.sub_den_dvd (q + ε) q
    rwa [add_sub_cancel_left] at this
  have hεd : ε.den = 2 ^ (j + 1) := Rat.inv_natCast_den_of_pos (by positivity)
  have : Odd ε.den := Odd.of_dvd_nat (hodd.mul hq) hd
  rw [hεd, pow_succ] at this
  exact Nat.not_odd_iff_even.mpr (even_two.mul_left _) this

/-- Both colours are dense in `ℚ`. -/
theorem exists_qOdd_btwn (k : Bool) {a b : ℚ} (h : a < b) : ∃ q, a < q ∧ q < b ∧ qOdd q = k := by
  cases k
  · obtain ⟨q, h1, h2, h3⟩ := exists_even_den_btwn h
    exact ⟨q, h1, h2, by simp [qOdd, h3]⟩
  · obtain ⟨q, h1, h2, h3⟩ := exists_odd_den_btwn h
    exact ⟨q, h1, h2, by simp [qOdd, h3]⟩

/-! ### The order `X` -/

/-- The size of the block `B_q`: `1` on `Q₁`, `encode q + 2` on `Q₂`. -/
def bsize (q : ℚ) : ℕ := if Odd q.den then 1 else Encodable.encode q + 2

theorem bsize_pos (q : ℚ) : 0 < bsize q := by unfold bsize; split_ifs <;> omega

theorem bsize_eq_one {q : ℚ} (h : qOdd q = true) : bsize q = 1 := by
  simp only [qOdd, decide_eq_true_eq] at h; simp [bsize, h]

/-- The rigid order `X = Σ_{q ∈ ℚ} B_q` -/
def X : Type := {p : ℚ ×ₗ ℕ // (ofLex p).2 < bsize (ofLex p).1}

namespace X

instance : LinearOrder X := inferInstanceAs (LinearOrder {p : ℚ ×ₗ ℕ // (ofLex p).2 < bsize (ofLex p).1})

instance : Countable X := inferInstanceAs (Countable {p : ℚ × ℕ // p.2 < bsize p.1})

/-- The block index of a point. -/
def q (x : X) : ℚ := (ofLex x.val).1

/-- The position of a point inside its block. -/
def i (x : X) : ℕ := (ofLex x.val).2

theorem i_lt (x : X) : x.i < bsize x.q := x.property

/-- The point `(q, i)` of `X`. -/
def mk (q : ℚ) (i : ℕ) (h : i < bsize q) : X := ⟨toLex (q, i), h⟩

/-- The first point of the block `B_q`. -/
def pt (q : ℚ) : X := mk q 0 (bsize_pos q)

@[simp] theorem mk_q (q : ℚ) (i : ℕ) (h) : (mk q i h).q = q := rfl
@[simp] theorem mk_i (q : ℚ) (i : ℕ) (h) : (mk q i h).i = i := rfl
@[simp] theorem pt_q (q : ℚ) : (pt q).q = q := rfl
@[simp] theorem pt_i (q : ℚ) : (pt q).i = 0 := rfl

theorem ext {x y : X} (h1 : x.q = y.q) (h2 : x.i = y.i) : x = y := by
  obtain ⟨⟨a, b⟩, _⟩ := x; obtain ⟨⟨c, d⟩, _⟩ := y
  simp only [q, i] at h1 h2; subst h1 h2; rfl

theorem eta (x : X) : mk x.q x.i x.i_lt = x := ext rfl rfl

theorem lt_iff {x y : X} : x < y ↔ x.q < y.q ∨ (x.q = y.q ∧ x.i < y.i) :=
  Prod.Lex.lt_iff

theorem le_iff {x y : X} : x ≤ y ↔ x.q < y.q ∨ (x.q = y.q ∧ x.i ≤ y.i) :=
  Prod.Lex.le_iff

theorem q_mono {x y : X} (h : x ≤ y) : x.q ≤ y.q := by
  rcases le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem pt_le_iff {r : ℚ} {x : X} : pt r ≤ x ↔ r ≤ x.q := by
  rw [le_iff]; simp only [pt_q, pt_i, zero_le, and_true]
  exact ⟨fun h => h.elim le_of_lt le_of_eq, fun h => (lt_or_eq_of_le h)⟩

theorem lt_pt_iff {r : ℚ} {x : X} : x < pt r ↔ x.q < r := by
  rw [← not_le, pt_le_iff, not_le]

theorem pt_strictMono : StrictMono pt := fun _ _ h => lt_iff.mpr (Or.inl h)

theorem pt_lt_pt {a b : ℚ} : pt a < pt b ↔ a < b := pt_strictMono.lt_iff_lt

/-- A point of a singleton block is its first point. -/
theorem eq_pt_of_qOdd {x : X} (h : qOdd x.q = true) : x = pt x.q := by
  refine ext rfl ?_
  have := x.i_lt; rw [bsize_eq_one h] at this; simp only [pt_i]; omega

instance : NoMinOrder X := ⟨fun x => ⟨pt (x.q - 1), lt_iff.mpr (Or.inl (by simp))⟩⟩
instance : NoMaxOrder X := ⟨fun x => ⟨pt (x.q + 1), lt_iff.mpr (Or.inl (by simp))⟩⟩
instance : Nonempty X := ⟨pt 0⟩

/-- The block `B_q`. -/
def block (r : ℚ) : Set X := {x | x.q = r}

theorem block_eq_range (r : ℚ) : block r = range fun j : Fin (bsize r) => mk r j j.isLt := by
  ext x
  refine ⟨fun hx => ⟨⟨x.i, hx ▸ x.i_lt⟩, ext hx.symm rfl⟩, ?_⟩
  rintro ⟨j, rfl⟩; rfl

theorem block_finite (r : ℚ) : (block r).Finite := by
  rw [block_eq_range]; exact finite_range _

theorem ncard_block (r : ℚ) : (block r).ncard = bsize r := by
  rw [block_eq_range, ncard_range_of_injective]
  · simp
  · intro a b h
    exact Fin.ext (congrArg X.i h)

/-- Two points span a finite interval iff they lie in the same block. -/
theorem finite_Ioo_iff {x y : X} (h : x < y) : (Ioo x y).Finite ↔ x.q = y.q := by
  constructor
  · intro hf
    by_contra hne
    have hlt : x.q < y.q := lt_of_le_of_ne (q_mono h.le) hne
    refine (Ioo_infinite hlt).image pt_strictMono.injective.injOn |>.mono ?_ |> fun h => h hf
    rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨lt_iff.mpr (Or.inl h1), lt_iff.mpr (Or.inl h2)⟩
  · intro he
    refine (block_finite x.q).subset fun z hz => ?_
    exact le_antisymm (he ▸ q_mono hz.2.le) (q_mono hz.1.le)

/-- **Rigidity**: the only strictly monotone surjection `X → X` is the identity. -/
theorem rigid {σ : X → X} (hσ : StrictMono σ) (hs : Function.Surjective σ) : σ = id := by
  let e : X ≃o X := hσ.orderIsoOfSurjective σ hs
  have he : ∀ x, e x = σ x := fun _ => rfl
  -- `e` preserves "same block"
  have same : ∀ x y, (e x).q = (e y).q ↔ x.q = y.q := by
    have key : ∀ x y, x < y → ((e x).q = (e y).q ↔ x.q = y.q) := by
      intro x y hxy
      rw [← finite_Ioo_iff hxy, ← finite_Ioo_iff (e.lt_iff_lt.mpr hxy), ← OrderIso.image_Ioo]
      exact ⟨fun h => (h.image e.symm).subset (by rw [OrderIso.symm_image_image]),
        fun h => h.image e⟩
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · exact key x y h
    · simp
    · rw [eq_comm, key y x h, eq_comm]
  set s : ℚ → ℚ := fun r => (e (pt r)).q with hs_def
  have hes : ∀ x, (e x).q = s x.q := fun x => (same x (pt x.q)).mpr rfl
  have s_inj : Function.Injective s := fun a b hab => by
    have := (same (pt a) (pt b)).mp hab; simpa using this
  have s_mono : StrictMono s := fun a b hab => by
    have h1 : e (pt a) < e (pt b) := e.lt_iff_lt.mpr (pt_lt_pt.mpr hab)
    exact lt_of_le_of_ne (q_mono h1.le) fun h => (s_inj h ▸ hab).false
  -- `e` maps `B_r` onto `B_{s r}`
  have himg : ∀ r, e '' block r = block (s r) := by
    intro r
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (hes w).trans (congrArg s hw)
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have : s (e.symm z).q = s r := by rw [← hes, e.apply_symm_apply]; exact hz
      exact s_inj this
  have hsize : ∀ r, bsize (s r) = bsize r := by
    intro r
    rw [← ncard_block, ← himg, ncard_image_of_injective _ e.injective, ncard_block]
  -- `s` fixes `Q₂`
  have hQ2 : ∀ r, ¬Odd r.den → s r = r := by
    intro r hr
    have h := hsize r
    have hr' : bsize r = Encodable.encode r + 2 := by simp [bsize, hr]
    by_cases hs' : Odd (s r).den
    · simp only [bsize, hs', ite_true, hr, ite_false] at h; omega
    · simp only [bsize, hs', ite_false, hr] at h
      exact Encodable.encode_injective (by omega)
  -- hence `s = id`
  have hsid : ∀ r, s r = r := by
    intro r
    rcases lt_trichotomy (s r) r with h | h | h
    · obtain ⟨t, ht1, ht2, ht⟩ := exists_even_den_btwn h
      have := s_mono ht2; rw [hQ2 t ht] at this; exact absurd (ht1.trans this) (lt_irrefl _)
    · exact h
    · obtain ⟨t, ht1, ht2, ht⟩ := exists_even_den_btwn h
      have := s_mono ht1; rw [hQ2 t ht] at this; exact absurd (this.trans ht2) (lt_irrefl _)
  -- inside a block `e` is an automorphism of a finite chain
  funext x
  let B := block x.q
  have hfin : Finite B := (block_finite x.q).to_subtype
  have hmap : ∀ z : B, e z.val ∈ B := fun z => by
    change (e z.val).q = x.q; rw [hes, hsid]; exact z.property
  let f : B → B := fun z => ⟨e z.val, hmap z⟩
  have hf : StrictMono f := fun a b hab => e.strictMono hab
  have hfs : Function.Surjective f := by
    intro z
    have hz : z.val ∈ e '' B := by rw [himg, hsid]; exact z.property
    obtain ⟨w, hw, hwz⟩ := hz
    exact ⟨⟨w, hw⟩, Subtype.ext hwz⟩
  have : hf.orderIsoOfSurjective f hfs = OrderIso.refl B := Subsingleton.elim _ _
  have := congrArg (fun g : B ≃o B => (g ⟨x, rfl⟩ : X)) this
  exact this

end X

/-! ### The tame semigroup `𝒞` -/

/-- `𝒞`: strictly monotone maps `X → X` whose image is tame with open end gaps. -/
def C : Set (X → X) := {f | StrictMono f ∧ IsTameSet (range f)}

namespace C

theorem strictMono {f : X → X} (hf : f ∈ C) : StrictMono f := hf.1

theorem injective {f : X → X} (hf : f ∈ C) : Function.Injective f := hf.1.injective

theorem not_surjective {f : X → X} (hf : f ∈ C) : ¬Function.Surjective f := fun h => by
  obtain ⟨x, hx⟩ := hf.2.exists_notMem
  exact hx (h x)

/-- `𝒞` is closed under composition. -/
theorem comp {f g : X → X} (hf : f ∈ C) (hg : g ∈ C) : f ∘ g ∈ C :=
  ⟨hf.1.comp hg.1, hf.2.range_comp hf.1 fun _ hx => hg.2.noLimit hx⟩

theorem id_notMem : (id : X → X) ∉ C := fun h => not_surjective h Function.surjective_id

/-- **(T)**: elements of `𝒞` with equal images are equal (rigidity of `X`). -/
theorem eq_of_range_eq {f g : X → X} (hf : f ∈ C) (hg : g ∈ C) (h : range f = range g) :
    f = g := by
  have hex : ∀ x, ∃ y, g y = f x := fun x => by
    have : f x ∈ range g := h ▸ mem_range_self x
    exact this
  choose σ hσ using hex
  have hmono : StrictMono σ := fun a b hab => by
    have : g (σ a) < g (σ b) := by rw [hσ, hσ]; exact hf.1 hab
    exact hg.1.lt_iff_lt.mp this
  have hsurj : Function.Surjective σ := fun y => by
    have : g y ∈ range f := h ▸ mem_range_self y
    obtain ⟨x, hx⟩ := this
    exact ⟨x, hg.1.injective ((hσ x).trans hx)⟩
  have hid := X.rigid hmono hsurj
  funext x
  rw [← hσ x, hid, id]

end C

end R_101578

end DartLean
