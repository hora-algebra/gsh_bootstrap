module

public import Std

@[expose] public section

/-!
Real signed table of Section 19.3. Entries can be compared relative
to any common recording position. They can also be moved across a
new origin with arbitrary integral relative residues.
-/
set_option autoImplicit false
namespace GSH.Forecast
variable {X : Type}

inductive Finish (X : Type) where
  | high (Z : X → Prop) (z : X)
  | singleU
  | lowV (Z : X → Prop) (v : X)

inductive Start (X : Type) where
  | high (x : X)
  | lowU (u : X)
  | singleV

structure Address where
  single : Int
  opposite : Int
  binary : Int
  deriving DecidableEq

def pos (p : Int) : Address := ⟨p,p,p⟩

structure Table (X : Type) where
  first : Int
  third : Int
  both : Int
  E : Int → X → Prop
  R : Int → X → Prop
  bin : Int → Bool

structure Row (X : Type) where
  kind : Finish X
  atEnd : Address

structure Column (X : Type) where
  kind : Start X
  atStart : Address

namespace Table
variable (T : Table X)

def shift (p : Int) (r : Address) : Address :=
  ⟨(r.single-p)%T.first,(r.opposite-p)%T.third,(r.binary-p)%T.both⟩

def delta (r c : Address) : Address :=
  ⟨(c.single-r.single)%T.first,(c.opposite-r.opposite)%T.third,
     (c.binary-r.binary)%T.both⟩

def good (d : Address) : Finish X → Start X → Prop
  | .high Z _, .high x => Z x
  | .high Z _, .lowU u => Z u
  | .high _ z, .singleV => ¬T.R d.opposite z
  | .singleU, .high x => T.E d.single x
  | .singleU, .lowU u => T.E d.single u
  | .singleU, .singleV => T.bin d.binary = true
  | .lowV Z _, .high x => Z x
  | .lowV Z _, .lowU u => Z u
  | .lowV _ v, .singleV => ¬T.R d.opposite v

def signed (r : Row X) (c : Column X) : Prop :=
  T.good (T.delta r.atEnd c.atStart) r.kind c.kind

def store (p : Int) (r : Row X) : Row X := ⟨r.kind,T.shift p r.atEnd⟩
def offer (p : Int) (c : Column X) : Column X := ⟨c.kind,T.shift p c.atStart⟩

theorem shifted (a b m p : Int) :
    ((b-p)%m-(a-p)%m)%m=(b-a)%m := by
  rw [← Int.sub_emod,show b-p-(a-p)=b-a by omega]

theorem shifted_delta (p : Int) (r c : Address) :
    T.delta (T.shift p r) (T.shift p c)=T.delta r c := by
  simp only [delta,shift,shifted]

theorem moved (r : Row X) (c : Column X) (p : Int) :
    T.signed (T.store p r) (T.offer p c) ↔ T.signed r c := by
  simp only [signed,store,offer,T.shifted_delta]

theorem agree {r r' : Row X} {c c' : Column X} {p p' : Int}
    (h : T.store p r=T.store p' r') (j : T.offer p c=T.offer p' c') :
    T.signed r c ↔ T.signed r' c' := by
  rw [← T.moved r c p,← T.moved r' c' p',h,j]

theorem repeated (a m p u : Int) :
    ((a-p)%m-u)%m=(a-(p+u))%m := by
  conv => lhs; rw [Int.sub_emod,Int.emod_emod]
  rw [← Int.sub_emod,show a-p-u=a-(p+u) by omega]

theorem shift_twice (p u : Int) (a : Address) :
    T.shift u (T.shift p a)=T.shift (p+u) a := by
  simp only [shift,repeated]

theorem store_twice (p u : Int) (r : Row X) :
    T.store u (T.store p r)=T.store (p+u) r := by
  simp only [store,T.shift_twice]

theorem offer_twice (p u : Int) (c : Column X) :
    T.offer u (T.offer p c)=T.offer (p+u) c := by
  simp only [offer,T.shift_twice]

theorem read {r : Row X} {c : Column X} {p : Int} (u : Int) :
    T.signed (T.store u (T.store p r)) (T.offer (p+u) c) ↔ T.signed r c := by
  rw [T.store_twice,T.moved]

theorem displacement {a b : Int} {r : Row X} {c : Column X}
    (endAt : r.atEnd=pos a) (startAt : c.atStart=pos b) :
    T.signed r c ↔ T.good ⟨(b-a)%T.first,(b-a)%T.third,(b-a)%T.both⟩ r.kind c.kind := by
  simp [signed,delta,endAt,startAt,pos]

end Table
end GSH.Forecast
