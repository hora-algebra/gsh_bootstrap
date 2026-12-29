module

public import GSH.Compare.Gap

@[expose] public section

/-!
Finite family of comparisons chosen before the clock.
The three constants, both balanced prescriptions and every
choice of target and high group are represented explicitly.
-/
set_option autoImplicit false
namespace GSH.Compare
noncomputable section
open Classical
variable {D E G T : Type} {d f : D} {e h : E} {g k : G} {i j : T}

inductive Fixed
| gap | small | middle

namespace Fixed

def value : Fixed → Int
| gap => far
| small => one
| middle => two

theorem digit (a : Fixed) : Digit B a.value := by
  cases a
  · exact far_ok
  · exact one_ok
  · exact two_ok

theorem listed : Listed Fixed :=
  ⟨[gap,small,middle],by intro x;cases x <;> simp⟩

end Fixed

inductive Low (D E : Type)
| U (owner : Option D) (a : Fixed)
| V (owner : Option E) (a : Fixed)
| balance

namespace Low

theorem listed (hd : Listed D) (he : Listed E) : Listed (Low D E) := by
  let f : Low D E → Option ((Option D ⊕ Option E) × Fixed)
    | U d a => some (.inl d,a)
    | V e a => some (.inr e,a)
    | balance => none
  exact Stages.listed_inj ((hd.opt.sumType he.opt).prod Fixed.listed).opt f
    (by intro x y;cases x <;> cases y <;> simp [f])

def pair (d : D) (e : E) : Low D E → Sides B
  | U none a => Sides.left a.digit
  | U (some f) a => if d=f then Sides.left a.digit else defaultL
  | V none a => Sides.right a.digit
  | V (some h) a => if e=h then Sides.right a.digit else defaultR
  | balance => shifted

theorem ownL (a : Fixed) : pair d e (U (some d) a)=Sides.left a.digit := by simp [pair]
theorem ownR (a : Fixed) : pair d e (V (some e) a)=Sides.right a.digit := by simp [pair]
theorem otherL (a : Fixed) (n : d≠f) : pair d e (U (some f) a)=defaultL := by simp [pair,n]
theorem otherR (a : Fixed) (n : e≠h) : pair d e (V (some h) a)=defaultR := by simp [pair,n]

end Low

inductive High (G : Type)
| left
| right
| bias (owner : Option G)

namespace High

theorem listed (hg : Listed G) : Listed (High G) := by
  let f : High G → Fin 2 ⊕ Option G
    | left => .inl 0
    | right => .inl 1
    | bias k => .inr k
  exact Stages.listed_inj ((Listed.fin 2).sumType hg.opt) f
    (by intro x y;cases x <;> cases y <;> simp [f])

def pair (g : G) : High G → Sides B
| left => defaultL
| right => defaultR
| bias none => triple
| bias (some k) => if g=k then triple else defaultL

theorem own : pair g (bias (some g))=triple := by simp [pair]

def tested : High G → Prop
| left | bias (some _) => True
| right | bias none => False

def permit : High G → Int → Prop
| left => fun x => x=0
| right => fun _ => True
| bias _ => I

theorem zero (k : High G) : k.permit 0 := by
  cases k
  · rfl
  · trivial
  · exact inner

variable {x y : Int}

theorem choice (k : High G) : pair g k=defaultL ∨ pair g k=defaultR ∨ pair g k=triple := by
  cases k with
  | left => exact Or.inl rfl
  | right => exact .inr (.inl rfl)
  | bias h =>
    cases h
    · exact .inr (.inr rfl)
    · simp only [pair];split
      · exact .inr (.inr rfl)
      · exact .inl rfl

theorem null (k : High G) : (pair g k).L 0 ∧ (pair g k).R 0 := by
  rcases choice (g:=g) k with eq|eq|eq <;> rw [eq]
  · exact ⟨rfl,valid⟩
  · exact ⟨valid,rfl⟩
  · exact ⟨inner,outer⟩

theorem nonnegL {k : High G} (a : (pair g k).L x) : 0≤x := by
  simpa using ((pair g k).good a (null k).2).1

theorem nonnegR {k : High G} (a : (pair g k).R y) : 0≤y := by
  simpa using ((pair g k).good (null k).1 a).1

theorem admits {k : High G} (a : (pair g k).L x) : k.permit x := by
  cases k with
  | left => exact a
  | right => trivial
  | bias h =>
    cases h
    · exact a
    · simp only [pair] at a;split at a
      · exact a
      · change x=0 at a;subst x;exact inner

end High

abbrev Recipe (D E G : Type) := Low D E × High G
abbrev Letter (D E G : Type) := (D × E) ⊕ G

theorem recipes (hd : Listed D) (he : Listed E) (hg : Listed G) :
    Listed (Recipe D E G) := (Low.listed hd he).prod (High.listed hg)

theorem letters (hd : Listed D) (he : Listed E) (hg : Listed G) :
    Listed (Letter D E G) := (hd.prod he).sumType hg

def pair (r : Recipe D E G) : Letter D E G → Sides B
  | .inl (d,e) => Low.pair d e r.1
  | .inr g => High.pair g r.2
end
end GSH.Compare

