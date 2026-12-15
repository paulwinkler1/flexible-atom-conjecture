import Std

/-!
Paul Winkler, A Proof of the Flexible Atom Conjecture
Formalised in Lean 4.33.0 by ChatGPT.

The paper adapts the construction of D. Carter,
“Finite k-existentially complete triangle-free graphs for all k”, §2.
-/

namespace FAC

def Finite (X : Type) := ∃ xs : List X, ∀ x, x ∈ xs

/-- A finite integral relation algebra. The last two axioms state the cycle law
    for arbitrary elements of the algebra. -/
structure RA where
  B : Type
  fin : Finite B
  le : B → B → Prop
  (bot top e : B)
  (meet join mul : B → B → B)
  (neg conv : B → B)
  refl : ∀ u, le u u
  trans : ∀ {u v w}, le u v → le v w → le u w
  anti : ∀ {u v}, le u v → le v u → u = v
  bottom : ∀ u, le bot u
  upper : ∀ u, le u top
  leMeet : ∀ u v w, le w (meet u v) ↔ le w u ∧ le w v
  joinLe : ∀ u v w, le (join u v) w ↔ le u w ∧ le v w
  dist : ∀ u v w, meet u (join v w) = join (meet u v) (meet u w)
  sep : ∀ u v, le u v ↔ meet (neg v) u = bot
  nn : ∀ u, neg (neg u) = u
  dm : ∀ u v, join u v = neg (meet (neg u) (neg v))
  integral : e ≠ bot ∧ ∀ u, u ≠ bot → le u e → u = e
  assoc : ∀ u v w, mul (mul u v) w = mul u (mul v w)
  unitL : ∀ u, mul e u = u
  unitR : ∀ u, mul u e = u
  convInv : ∀ u, conv (conv u) = u
  convLe : ∀ u v, le u v ↔ le (conv u) (conv v)
  convBot : conv bot = bot
  convE : conv e = e
  convMul : ∀ u v, conv (mul u v) = mul (conv v) (conv u)
  cycleL : ∀ u v w, meet (mul u v) w ≠ bot ↔ meet (mul (conv u) w) v ≠ bot
  cycleR : ∀ u v w, meet (mul u v) w ≠ bot ↔ meet (mul w (conv v)) u ≠ bot

namespace RA

variable (R : RA)

abbrev Atom := {a : R.B // a ≠ R.bot ∧ ∀ b, b ≠ R.bot → R.le b a → b = a}
def id : R.Atom := ⟨R.e, R.integral⟩
abbrev P := {a : R.Atom // a ≠ R.id}
def ok (a b c : R.Atom) := R.le c.val (R.mul a.val b.val)
def Flexible (f : R.P) := ∀ a b : R.P, R.ok a.val b.val f.val

theorem conv_ne {u : R.B} (h : u ≠ R.bot) : R.conv u ≠ R.bot := by
  intro he
  apply h
  rw [← R.convInv u, he, R.convBot]

def cv (a : R.Atom) : R.Atom := by
  refine ⟨R.conv a.val, R.conv_ne a.property.1, ?_⟩
  intro u hn hu
  have h := (R.convLe ..).mp hu
  rw [R.convInv] at h
  rw [← R.convInv u, a.property.2 _ (R.conv_ne hn) h]

theorem inv (a : R.Atom) : R.cv (R.cv a) = a := Subtype.ext (R.convInv _)
theorem cv_id : R.cv R.id = R.id := Subtype.ext R.convE

theorem flip (a b c : R.Atom) : R.ok a b c ↔ R.ok (R.cv b) (R.cv a) (R.cv c) := by
  unfold ok
  rw [R.convLe, R.convMul]
  rfl

theorem nz {u v : R.B} (h : R.le u v) (hn : u ≠ R.bot) : v ≠ R.bot :=
  fun he => hn (R.anti (he ▸ h) (R.bottom _))

theorem overlap (a : R.Atom) (u : R.B) : R.le a.val u ↔ R.meet u a.val ≠ R.bot := by
  constructor
  · intro h
    exact R.nz ((R.leMeet ..).mpr ⟨h, R.refl _⟩) a.property.1
  · intro h
    obtain ⟨h₁, h₂⟩ := (R.leMeet ..).mp (R.refl (R.meet u a.val))
    rwa [a.property.2 _ h h₂] at h₁

theorem left (a b c : R.Atom) : R.ok a b c ↔ R.ok (R.cv a) c b := by
  unfold ok
  rw [R.overlap c, R.overlap b]
  exact R.cycleL ..

theorem right (a b c : R.Atom) : R.ok a b c ↔ R.ok c (R.cv b) a := by
  unfold ok
  rw [R.overlap c, R.overlap a]
  exact R.cycleR ..

end RA

namespace Finite
variable {U V : Type}

theorem pull {g : U → V} (hv : Finite V) (hg : Function.Injective g) : Finite U := by
  classical
  obtain ⟨vs, hv⟩ := hv
  refine ⟨vs.filterMap (fun v => if h : ∃ u, g u = v then some h.choose else none), fun u =>
    List.mem_filterMap.mpr ⟨g u, hv _, ?_⟩⟩
  have h : ∃ a, g a = g u := ⟨u, rfl⟩
  simp [h, hg h.choose_spec]

theorem sum (hu : Finite U) (hv : Finite V) : Finite (U ⊕ V) := by
  obtain ⟨u, a⟩ := hu
  obtain ⟨v, b⟩ := hv
  exact ⟨u.map .inl ++ v.map .inr, by intro x; cases x <;> simp [a, b]⟩

theorem functions (hu : Finite U) (hv : Finite V) (v : V) : Finite (U → V) := by
  classical
  obtain ⟨us, hu⟩ := hu
  obtain ⟨vs, hv⟩ := hv
  suffices ∀ l : List U, ∃ fs : List (U → V), ∀ g : U → V,
      ∃ f ∈ fs, ∀ i ∈ l, f i = g i by
    obtain ⟨fs, h⟩ := this us
    refine ⟨fs, fun g => ?_⟩
    obtain ⟨f, hf, he⟩ := h g
    exact (show f = g from funext fun i => he i (hu i)) ▸ hf
  intro l
  induction l with
  | nil => exact ⟨[fun _ => v], fun _ => ⟨_, .head _, by simp⟩⟩
  | cons u l ih =>
    obtain ⟨fs, h⟩ := ih
    refine ⟨fs.flatMap (fun f => vs.map (fun x i => if i = u then x else f i)), fun g => ?_⟩
    obtain ⟨f, hf, he⟩ := h g
    refine ⟨_, List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨g u, hv _, rfl⟩⟩, ?_⟩
    intro i hi
    split <;> grind

theorem rank (hu : Finite U) : ∃ r : U → Nat, Function.Injective r := by
  obtain ⟨xs, h⟩ := hu
  let i (x : U) := (List.mem_iff_get.mp (h x)).choose
  have hi (x : U) : xs.get (i x) = x := (List.mem_iff_get.mp (h x)).choose_spec
  exact ⟨fun x => (i x).val, fun {a b} e =>
    (hi a).symm.trans ((congrArg xs.get (Fin.ext e)).trans (hi b))⟩

end Finite

-- (1)  Differences and sums in ℤ/29ℤ.
abbrev W := Fin 29

def D (d : W) : Prop := d.val ∈ [1, 7, 16, 20, 23, 24, 25]

instance (d : W) : Decidable (D d) := by
  unfold D
  infer_instance

theorem pred (u v : W) : ∃ t : W, D (t - u) ∧ D (t - v) := by
  have cover : ∀ x : W, ∃ d : W, D d ∧ D (d + x) := by decide +kernel
  obtain ⟨d, hd, hx⟩ := cover (u - v)
  exact ⟨d + u, by rwa [show d + u - u = d by grind],
    by rwa [show d + u - v = d + (u - v) by grind]⟩

theorem noLoop (t : W) : ¬ D (t - t) := by
  rw [Fin.sub_self]
  decide

theorem noTwo {u v : W} : D (u - v) → ¬ D (v - u) := by
  have h : ∀ a : W, D a → ¬ D (-a) := by decide +kernel
  rw [show v - u = -(u - v) by grind]
  exact h (u - v)

theorem noThree {u v w : W} : D (u - v) → D (v - w) → ¬ D (w - u) := by
  have h : ∀ a : W, D a → ∀ b : W, D b → ¬ D (-(a + b)) := by decide +kernel
  rw [show w - u = -((u - v) + (v - w)) by grind]
  exact fun hu => h (u - v) hu (v - w)

theorem targets (t : W) :
    D (t - (t - 1)) ∧ D (t - (t - 7)) ∧ t - 1 ≠ t - 7 := by
  revert t
  decide +kernel

-- The first column consists of t and a. The other 16 columns consist of s and r.
-- The two lower rows are indexed by false and true. The position (0,0) is I.typ.
abbrev J := Fin 16
inductive I where
  | typ
  | atom (i : Bool)
  | ask (j : J)
  | val (i : Bool) (j : J)

theorem finiteI : Finite I := by
  let js := List.finRange 16
  refine ⟨[.typ, .atom false, .atom true] ++ js.map .ask ++
    js.map (.val false) ++ js.map (.val true), ?_⟩
  rintro (_ | i | j | ⟨i, j⟩) <;> simp [js] <;> cases i <;> simp

abbrev Entry (P : Type) := W ⊕ P ⊕ I

structure X (P : Type) where
  t : W
  a : Bool → P
  s : J → I
  r : Bool → J → Entry P
  first : s 0 = .typ
  start : ∀ i, ∃ w, r i 0 = .inl w ∧ D (t - w)
  sep : r false ≠ r true

namespace X
variable {P : Type} {x y z : X P} {i k : Bool}

def get (x : X P) : I → Entry P
  | .typ => .inl x.t
  | .atom i => .inr (.inl (x.a i))
  | .ask j => .inr (.inr (x.s j))
  | .val i j => x.r i j

theorem inj : Function.Injective (get (P := P)) := by
  intro x y h
  have ht : x.t = y.t := Sum.inl.inj (congrFun h .typ)
  have ha : x.a = y.a := funext fun i => Sum.inl.inj (Sum.inr.inj (congrFun h (.atom i)))
  have hs : x.s = y.s := funext fun j => Sum.inr.inj (Sum.inr.inj (congrFun h (.ask j)))
  have hr : x.r = y.r := funext fun i => funext fun j => congrFun h (.val i j)
  cases x; cases y; congr

theorem finite (hp : Finite P) : Finite (X P) :=
  Finite.pull (finiteI.functions
    (Finite.sum ⟨List.finRange 29, List.mem_finRange⟩ (hp.sum finiteI)) (.inl 0)) inj

-- (2)  x →ᵢ y
def Hit (x : X P) (i : Bool) (y : X P) := ∀ j, y.get (x.s j) = x.r i j
def Arc (x y : X P) := ∃ i, x.Hit i y

theorem unique (h : x.Hit i y) (g : x.Hit k y) : i = k := by
  have e : x.r i = x.r k := funext fun j => (h j).symm.trans (g j)
  have := x.sep
  cases i <;> cases k <;> grind

theorem firstEntry (h : x.Hit i y) : Sum.inl y.t = x.r i 0 := by
  simpa only [x.first, get] using h 0

theorem step (h : x.Arc y) : D (x.t - y.t) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨w, hw, hd⟩ := x.start i
  rwa [Sum.inl.inj ((firstEntry hi).trans hw)]

theorem asymm (h : x.Arc y) : ¬ y.Arc x := fun g => noTwo (step h) (step g)

theorem apart (h : x.Arc y) : x ≠ y := by
  rintro rfl
  exact noLoop _ (step h)

theorem same (h : x.Hit i y) (g : x.Hit i z) : ¬ y.Arc z := by
  have e := Sum.inl.inj ((firstEntry h).trans (firstEntry g).symm)
  intro a
  have ha := step a
  rw [e] at ha
  exact noLoop _ ha

variable {u v : X P}

-- If x ↛ᵢ y, record the three positions witnessing this.
noncomputable def block (x y : X P) (i : Bool) : List I := by
  classical
  let s : I × I × I :=
    if h : ¬ x.Hit i y then
      let j := (Classical.not_forall.mp h).choose
      (.ask j, .val i j, x.s j)
    else (.typ, .typ, .typ)
  exact [s.1, s.2.1, s.2.2]

noncomputable def positions (x y : X P) (p : I) :=
  [.typ, .atom false, .atom true, p] ++ block x y false ++ block x y true ++
    block y x false ++ block y x true

theorem transfer (h : u.Hit i v)
    (e : ∀ q ∈ block x y i, u.get q = x.get q ∧ v.get q = y.get q) :
    x.Hit i y := by
  apply Classical.byContradiction
  intro hn
  let j := (Classical.not_forall.mp hn).choose
  have fail : y.get (x.s j) ≠ x.r i j := (Classical.not_forall.mp hn).choose_spec
  simp only [block, dif_pos hn] at e
  have e₁ : u.s j = x.s j := Sum.inr.inj (Sum.inr.inj (e (.ask j) (.head _)).1)
  have e₂ : u.r i j = x.r i j := (e (.val i j) (.tail _ (.head _))).1
  have e₃ := (e (x.s j) (.tail _ (.tail _ (.head _)))).2
  exact fail (by rw [← e₃, ← e₁, h j, e₂])

-- If u →ᵢ v, then x →ᵢ y and the two arrows have the same label.
theorem preserve {p : I}
    (e : ∀ q ∈ positions x y p, u.get q = x.get q ∧ v.get q = y.get q)
    (h : u.Hit i v) : x.Hit i y ∧ u.a i = x.a i := by
  constructor
  · apply transfer h
    intro q hq
    apply e
    cases i <;> simp only [positions, List.mem_append] <;> grind only
  · have hm : I.atom i ∈ positions x y p := by cases i <;> simp [positions]
    exact Sum.inl.inj (Sum.inr.inj (e _ hm).1)

theorem swap {p : I}
    (e : ∀ q ∈ positions x y p, u.get q = x.get q ∧ v.get q = y.get q) :
    ∀ q ∈ positions y x p, v.get q = y.get q ∧ u.get q = x.get q := by
  intro q h
  exact (e q (by simp only [positions, List.mem_append] at h ⊢; grind only)).symm

theorem select (x y : X P) (ne : x ≠ y) (a b : P) :
    ∃ z : X P, z.a false = a ∧ z.a true = b ∧ z.Hit false x ∧ z.Hit true y ∧
      ∀ u v, z.Hit false u → z.Hit true v →
        (∀ i, u.Hit i v → x.Hit i y ∧ u.a i = x.a i) ∧
        (∀ i, v.Hit i u → y.Hit i x ∧ v.a i = y.a i) := by
  obtain ⟨t, hx, hy⟩ := pred x.t y.t
  obtain ⟨p, hp⟩ := Classical.not_forall.mp (show ¬ ∀ p, x.get p = y.get p from
    fun h => ne (inj (funext h)))
  let s : J → I := fun j => (positions x y p).get j
  let z : X P := {
    t := t
    a := fun i => if i then b else a
    s := s
    r := fun i j => (if i then y else x).get (s j)
    first := rfl
    start := by
      intro i
      cases i
      · exact ⟨x.t, rfl, hx⟩
      · exact ⟨y.t, rfl, hy⟩
    sep := fun e => hp (congrFun e 3) }
  refine ⟨z, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro u v hu hv
  have e : ∀ q ∈ positions x y p, u.get q = x.get q ∧ v.get q = y.get q := by
    intro q hq
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨hu j, hv j⟩
  exact ⟨fun _ => preserve e, fun _ => preserve (swap e)⟩

def base (f : P) (t : W) : X P where
  t := t
  a := fun _ => f
  s := fun _ => .typ
  r := fun i _ => .inl (if i then t - 7 else t - 1)
  first := rfl
  start := by
    intro i
    cases i
    · exact ⟨_, rfl, (targets t).1⟩
    · exact ⟨_, rfl, (targets t).2.1⟩
  sep := fun e => (targets t).2.2 (Sum.inl.inj (congrFun e 0))

end X

namespace RA

variable {R : RA} {f : R.P}

theorem finiteP (R : RA) : Finite R.P :=
  R.fin.pull (g := fun a : R.P => a.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))

theorem cv_ne {a : R.Atom} (h : a ≠ R.id) : R.cv a ≠ R.id :=
  fun e => h (by rw [← R.inv a, e, R.cv_id])

theorem last (hf : R.Flexible f) {a b c : R.Atom} (ha : a ≠ R.id) (hb : b ≠ R.id)
    (h : c = f.val ∨ c = R.cv f.val) : R.ok a b c := by
  rcases h with rfl | rfl
  · exact hf ⟨a, ha⟩ ⟨b, hb⟩
  · rw [R.flip, R.inv]
    exact hf ⟨_, cv_ne hb⟩ ⟨_, cv_ne ha⟩

structure Labels (f : R.P) where
  L : X R.P → X R.P → R.Atom
  diag : ∀ x y, L x y = R.id ↔ x = y
  rev : ∀ x y, L y x = R.cv (L x y)
  hit : ∀ {x y i}, X.Hit x i y → L x y = (x.a i).val
  other : ∀ {x y}, x ≠ y → ¬ x.Arc y → ¬ y.Arc x → L x y = f.val ∨ L x y = R.cv f.val

theorem labels (f : R.P) : Nonempty (Labels f) := by
  classical
  obtain ⟨r, hr⟩ := (X.finite R.finiteP).rank
  let L (x y : X R.P) : R.Atom :=
    if h : x.Arc y then (x.a h.choose).val
    else if h : y.Arc x then R.cv (y.a h.choose).val
    else if x = y then R.id else if r x < r y then f.val else R.cv f.val
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x y
    by_cases h : x.Arc y
    · simp [L, h, X.apart h, (x.a h.choose).property]
    by_cases g : y.Arc x
    · simp [L, h, g, (X.apart g).symm, cv_ne (y.a g.choose).property]
    simp only [L, dif_neg h, dif_neg g]
    grind only [f.property, cv_ne f.property]
  · intro x y
    by_cases h : x.Arc y
    · simp [L, h, X.asymm h]
    by_cases g : y.Arc x
    · simp [L, g, h, R.inv]
    by_cases e : x = y
    · subst y; simp [L, h, R.cv_id]
    have n : r x ≠ r y := fun eq => e (hr eq)
    simp only [L, dif_neg h, dif_neg g, if_neg e, if_neg (Ne.symm e)]
    split <;> split <;> first | rfl | exact (R.inv _).symm | omega
  · intro x y i h
    have e : x.Arc y := ⟨i, h⟩
    simp only [L, dif_pos e, X.unique e.choose_spec h]
  · intro x y e h g
    simp only [L, dif_neg h, dif_neg g, if_neg e]
    split <;> simp

namespace Labels

variable (l : Labels f) {x y z : X R.P}

-- (3)  Membership in A.
def Good (z : X R.P) := ∀ ⦃x y⦄, z.Hit false x → z.Hit true y →
  R.ok (z.a false).val (l.L x y) (z.a true).val

theorem div (h : x ≠ y) : l.L x y ≠ R.id := mt (l.diag x y).mp h

theorem sep (h : z.Hit false x) (g : z.Hit true y) : x ≠ y := by
  rintro rfl
  exact Bool.false_ne_true (X.unique h g)

theorem baseGood (hf : R.Flexible f) (t : W) : l.Good (X.base f t) :=
  fun _ _ h g => hf f ⟨_, l.div (sep h g)⟩

theorem source (hf : R.Flexible f) (hz : l.Good z)
    (zx : z ≠ x) (xy : x ≠ y) (zy : z ≠ y) (nx : ¬ x.Arc z) (ny : ¬ y.Arc z) :
    R.ok (l.L z x) (l.L x y) (l.L z y) := by
  by_cases hx : z.Arc x
  case neg =>
    rw [R.right]
    exact last hf (l.div zy) (cv_ne (l.div xy)) (l.other zx hx nx)
  by_cases hy : z.Arc y
  case neg => exact last hf (l.div zx) (l.div xy) (l.other zy hy ny)
  obtain ⟨i, h⟩ := hx
  obtain ⟨k, g⟩ := hy
  by_cases e : i = k
  · subst k
    rw [R.left]
    exact last hf (cv_ne (l.div zx)) (l.div zy) (l.other xy (X.same h g) (X.same g h))
  rw [l.hit h, l.hit g]
  cases i <;> cases k
  · contradiction
  · exact hz h g
  · rw [R.right, ← l.rev x y]
    exact hz g h
  · contradiction

theorem sound (hf : R.Flexible f) (hx : l.Good x) (hy : l.Good y) (hz : l.Good z)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    R.ok (l.L x y) (l.L y z) (l.L x z) := by
  have src : (¬ y.Arc x ∧ ¬ z.Arc x) ∨ (¬ x.Arc y ∧ ¬ z.Arc y) ∨
      (¬ x.Arc z ∧ ¬ y.Arc z) := by
    have noncyclic {a b c : X R.P} (p : a.Arc b) (q : b.Arc c) : ¬ c.Arc a :=
      fun r => noThree (X.step p) (X.step q) (X.step r)
    grind only [X.asymm]
  rcases src with h | h | h
  · exact l.source hf hx xy yz xz h.1 h.2
  · rw [R.left, ← l.rev x y]
    exact l.source hf hy xy.symm xz yz h.1 h.2
  · rw [R.flip, ← l.rev y z, ← l.rev x y, ← l.rev x z]
    exact l.source hf hz yz.symm xy.symm xz.symm h.2 h.1

-- The claim in the paper.
theorem witness (hf : R.Flexible f) (ne : x ≠ y) (a b : R.P)
    (hab : R.ok a.val (l.L x y) b.val) :
    ∃ z : {z // l.Good z}, l.L z.val x = a.val ∧ l.L z.val y = b.val := by
  obtain ⟨z, ha, hb, hx, hy, hs⟩ := X.select x y ne a b
  refine ⟨⟨z, ?_⟩, (l.hit hx).trans (congrArg Subtype.val ha),
    (l.hit hy).trans (congrArg Subtype.val hb)⟩
  intro u v hu hv
  obtain ⟨p, q⟩ := hs u v hu hv
  -- (4)  The possible values of λ(u, v).
  have keep : l.L u v = l.L x y ∨ l.L u v = f.val ∨ l.L u v = R.cv f.val := by
    by_cases h : u.Arc v
    · obtain ⟨i, hi⟩ := h
      obtain ⟨h', e⟩ := p i hi
      exact .inl (by rw [l.hit hi, l.hit h', e])
    by_cases g : v.Arc u
    · obtain ⟨i, hi⟩ := g
      obtain ⟨h', e⟩ := q i hi
      exact .inl (by rw [l.rev v u, l.rev y x, l.hit hi, l.hit h', e])
    exact .inr (l.other (sep hu hv) h g)
  rw [ha, hb]
  rcases keep with e | e
  · rwa [e]
  · rw [R.left]
    exact last hf (cv_ne a.property) b.property e

end Labels

end RA

namespace RA

variable (R : RA)

/-- Descend among the strict nonzero predecessors of u. -/
theorem below (u : R.B) (hu : u ≠ R.bot) : ∃ a : R.Atom, R.le a.val u := by
  obtain ⟨xs, hxs⟩ := R.fin
  have cover : ∀ b, b ≠ R.bot → R.le b u → b ≠ u → b ∈ xs := fun b _ _ _ => hxs b
  clear hxs
  induction xs generalizing u with
  | nil =>
    exact ⟨⟨u, hu, fun b hb h => Classical.byContradiction fun ne =>
      List.not_mem_nil (cover b hb h ne)⟩, R.refl _⟩
  | cons a xs ih =>
    by_cases h : a ≠ R.bot ∧ R.le a u ∧ a ≠ u
    · obtain ⟨b, hb⟩ := ih a h.1 (fun c hc hca hne => by
        have hcu := R.trans hca h.2.1
        have h' : c ≠ u := fun he => h.2.2 (R.anti h.2.1 (he ▸ hca))
        exact (List.mem_cons.mp (cover c hc hcu h')).resolve_left hne)
      exact ⟨b, R.trans hb h.2.1⟩
    · exact ih u hu fun b hb hbu hne =>
        (List.mem_cons.mp (cover b hb hbu hne)).resolve_left fun he =>
          h (he ▸ And.intro hb ⟨hbu, hne⟩)

theorem hit (u v : R.B) :
    R.meet u v ≠ R.bot ↔ ∃ a : R.Atom, R.le a.val v ∧ R.le a.val u := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := R.below _ h
    exact ⟨a, ((R.leMeet ..).mp ha).symm⟩
  · rintro ⟨a, ha⟩
    exact R.nz ((R.leMeet ..).mpr ha.symm) a.property.1

/-- An atom below a product lies below a product of atoms. -/
theorem split (u v : R.B) (c : R.Atom) :
    R.le c.val (R.mul u v) ↔
      ∃ a : R.Atom, R.le a.val u ∧ ∃ b : R.Atom, R.le b.val v ∧ R.ok a b c := by
  rw [R.overlap, R.cycleR, R.hit]
  apply exists_congr
  intro a
  rw [R.overlap a (R.mul c.val (R.conv v)), ← R.cycleR, R.cycleL, R.hit]
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  rw [R.overlap b (R.mul (R.conv a.val) c.val), ← R.cycleL, ← R.overlap]
  rfl

theorem negAtom (a : R.Atom) (u : R.B) : R.le a.val (R.neg u) ↔ ¬ R.le a.val u := by
  rw [R.sep, R.nn, R.overlap]
  simp

theorem inclusion {u v : R.B} (h : ∀ a : R.Atom, R.le a.val u → R.le a.val v) : R.le u v := by
  rw [R.sep]
  apply Classical.byContradiction
  intro hne
  obtain ⟨a, ha, hna⟩ := (R.hit ..).mp hne
  exact (R.negAtom ..).mp hna (h a ha)

theorem leAtom (a b : R.Atom) : R.le a.val b.val ↔ a = b :=
  ⟨fun h => Subtype.ext (b.property.2 _ a.property.1 h), fun h => h ▸ R.refl _⟩

theorem idL (a b : R.Atom) : R.ok R.id a b ↔ b = a := by
  change R.le b.val (R.mul R.e a.val) ↔ _
  rw [R.unitL, R.leAtom]

theorem idR (a b : R.Atom) : R.ok a R.id b ↔ b = a := by
  change R.le b.val (R.mul a.val R.e) ↔ _
  rw [R.unitR, R.leAtom]

/-- A square representation on A, preserving the entire relation algebra signature. -/
def Rep (A : Type) : Prop := Nonempty A ∧ ∃ M : R.B → A → A → Prop,
  Function.Injective M ∧
  (∀ x y, ¬ M R.bot x y) ∧ (∀ x y, M R.top x y) ∧
  (∀ x y, M R.e x y ↔ x = y) ∧
  (∀ u v x y, M (R.meet u v) x y ↔ M u x y ∧ M v x y) ∧
  (∀ u v x y, M (R.join u v) x y ↔ M u x y ∨ M v x y) ∧
  (∀ u x y, M (R.neg u) x y ↔ ¬ M u x y) ∧
  (∀ u x y, M (R.conv u) x y ↔ M u y x) ∧
  (∀ u v x y, M (R.mul u v) x y ↔ ∃ z, M u x z ∧ M v z y)

theorem represent {A : Type} (f : R.P) (hf : R.Flexible f) (L : A → A → R.Atom)
    (diag : ∀ x y, L x y = R.id ↔ x = y) (rev : ∀ x y, L y x = R.cv (L x y))
    (sound : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → R.ok (L x y) (L y z) (L x z))
    (full : ∀ x y, x ≠ y → ∀ a b : R.P, R.ok a.val (L x y) b.val →
        ∃ z, L z x = a.val ∧ L z y = b.val)
    (many : ∀ x : A, ∃ y : A, y ≠ x) (ne : Nonempty A) : R.Rep A := by
  have realise (x : A) (a : R.Atom) : ∃ z, L z x = a := by
    by_cases ha : a = R.id
    · exact ⟨x, ((diag x x).mpr rfl).trans ha.symm⟩
    obtain ⟨y, hy⟩ := many x
    have hd := mt (diag x y).mp (Ne.symm hy)
    obtain ⟨z, hz, _⟩ := full x y (Ne.symm hy) ⟨a, ha⟩ f (hf ⟨a, ha⟩ ⟨L x y, hd⟩)
    exact ⟨z, hz⟩
  have triangle (x y z : A) : R.ok (L x y) (L y z) (L x z) := by
    by_cases h : x = y
    · subst y; rw [(diag x x).mpr rfl, R.idL]
    by_cases i : y = z
    · subst z; rw [(diag y y).mpr rfl, R.idR]
    by_cases j : x = z
    · subst z; rw [(diag x x).mpr rfl, R.left, R.idR, rev x y]
    exact sound x y z h i j
  have witness (x y : A) (a b : R.Atom) (h : R.ok a b (L x y)) :
      ∃ z, L x z = a ∧ L z y = b := by
    by_cases ha : a = R.id
    · subst a; exact ⟨x, (diag x x).mpr rfl, (R.idL ..).mp h⟩
    by_cases hb : b = R.id
    · subst b; exact ⟨y, (R.idR ..).mp h, (diag y y).mpr rfl⟩
    have h' := (R.left ..).mp h
    suffices ∃ z, L z x = R.cv a ∧ L z y = b by
      obtain ⟨z, hz, e⟩ := this
      exact ⟨z, by rw [rev z x, hz, R.inv], e⟩
    by_cases e : x = y
    · subst y
      rw [(diag x x).mpr rfl, R.idR] at h'
      obtain ⟨z, hz⟩ := realise x b
      exact ⟨z, hz.trans h', hz⟩
    exact full x y e ⟨R.cv a, cv_ne ha⟩ ⟨b, hb⟩ h'
  let M := fun (u : R.B) (x y : A) => R.le (L x y).val u
  refine ⟨ne, M, ?_, ?_, fun _ _ => R.upper _, ?_, fun _ _ _ _ => R.leMeet .., ?_,
    fun _ _ _ => R.negAtom .., ?_, ?_⟩
  · intro u v e
    have h (a : R.Atom) : R.le a.val u ↔ R.le a.val v := by
      obtain ⟨x⟩ := ne
      obtain ⟨z, hz⟩ := realise x a
      rw [← hz]
      change M u z x ↔ M v z x
      rw [e]
    exact R.anti (R.inclusion fun a => (h a).mp) (R.inclusion fun a => (h a).mpr)
  · exact fun x y h => (L x y).property.1 (R.anti h (R.bottom _))
  · exact fun x y => (R.leAtom (L x y) R.id).trans (diag x y)
  · intro u v x y
    dsimp [M]
    rw [R.dm, R.negAtom, R.leMeet, R.negAtom, R.negAtom]
    rw [← not_or, Classical.not_not]
  · intro u x y
    dsimp [M]
    rw [rev x y, R.convLe (L x y).val (R.conv u), R.convInv]
    rfl
  · intro u v x y
    rw [show M (R.mul u v) x y ↔ _ from R.split u v (L x y)]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      obtain ⟨z, hz, e⟩ := witness x y a b h
      exact ⟨z, by simpa only [M, hz] using ha, by simpa only [M, e] using hb⟩
    · rintro ⟨z, hz, e⟩
      exact ⟨L x z, hz, L z y, e, triangle x z y⟩

/-- Every finite integral relation algebra with a flexible atom has a finite square representation. -/
theorem flexibleAtom (R : RA) (f : R.P) (hf : R.Flexible f) :
    ∃ A : Type, Finite A ∧ R.Rep A := by
  obtain ⟨l⟩ := labels f
  let A := {z // l.Good z}
  let pt (t : W) : A := ⟨X.base f t, l.baseGood hf t⟩
  refine ⟨A, (X.finite R.finiteP).pull (g := fun a : A => a.val) (fun _ _ => Subtype.ext),
    R.represent f hf (fun x y : A => l.L x.val y.val) ?_ (fun _ _ => l.rev ..)
      ?_ ?_ ?_ ⟨pt 0⟩⟩
  · intro x y
    exact (l.diag ..).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  · intro x y z xy yz xz
    exact l.sound hf x.property y.property z.property
      (mt Subtype.ext xy) (mt Subtype.ext yz) (mt Subtype.ext xz)
  · intro x y ne
    exact l.witness hf (mt Subtype.ext ne)
  · intro x
    by_cases h : pt 0 = x
    · subst x
      exact ⟨pt 1, fun e => (by decide : (1 : W) ≠ 0) (congrArg (fun u : A => u.val.t) e)⟩
    exact ⟨pt 0, h⟩

end RA
end FAC

#print axioms FAC.RA.flexibleAtom
