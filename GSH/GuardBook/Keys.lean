module

public import GSH.GuardBook.Shape

@[expose] public section

/-!
R is exactly the projection of a right primary used in the
direct instruction. A is the finite alphabet of necklaces
and P a finite alphabet of phases. A single extra address
alphabet is used even when a phase has several alignments.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P R I : Type} {x y z w u v h : Int}
variable {s : Scale} {i : I} {a : A} {p : P} {o : R}


abbrev Name (I : Type) := I ⊕ Fin 1000
abbrev Basic (A P R : Type) := A × (Unit ⊕ ((R × R) ⊕ P))
abbrev Far (A I : Type) := A × Addresses.Place (Name I)
abbrev Place (A P R I : Type) := Basic A P R ⊕ Far A I

namespace Place
def turn (a : A) : Place A P R I := .inl (a,.inl ())
def compare (a : A) (o t : R) : Place A P R I := .inl (a,.inr (.inl (o,t)))
def check (a : A) (p : P) : Place A P R I := .inl (a,.inr (.inr p))
def key (a : A) (f : Addresses.Place (Name I)) : Place A P R I := .inr (a,f)
end Place

structure Params (A P : Type) where
  lamp : Option (A × P)
  plain : Bool
  knob : Fin 20
  index : Fin 1000

structure Print (A P R : Type) where
  lamp : Option (A × P)
  right : R
  knob : Option (Fin 20)

structure Key (A P R I : Type) extends Print A P R where
  index : Option (Name I)

namespace Print
variable (m : Print A P R)
def native (a : A) := ∃ p, m.lamp=some (a,p)
def atPhase (a : A) (p : P) := m.lamp=some (a,p)

theorem atPhase.native (e : m.atPhase a p) : m.native a := ⟨p,e⟩

def orient (s : Scale) (a : A) : Shape s :=
  if m.native a then .right 0 s.zero else .right s.gap s.tag

def pair (s : Scale) (a : A) (o t : R) : Shape s :=
  if m.native a then .left 0 s.zero
  else if m.right=o then .right 0 s.zero
  else if m.right=t then .right s.gap s.tag
  else .left 0 s.zero

def phase (s : Scale) (a : A) (p : P) : Shape s :=
  if m.atPhase a p then
    match m.knob with
    | none => .left 0 s.zero
    | some j => .left (s.level j) (s.level_ok j)
  else .right 0 s.zero

def basic (s : Scale) : Basic A P R → Shape s
  | (a,.inl _) => m.orient s a
  | (a,.inr (.inl (u,v))) => m.pair s a u v
  | (a,.inr (.inr p)) => m.phase s a p

end Print

namespace Key
variable (m : Key A P R I)
def address (s : Scale) (a : A) (f : Addresses.Place (Name I)) : Shape s :=
  if m.native a then
    match m.index with
    | none => .left 0 s.zero
    | some j => .left (Addresses.loc s.step j f) (s.location j f)
  else .foreign

def gate (s : Scale) : Place A P R I → Shape s
  | .inl i => m.basic s i
  | .inr (a,f) => m.address s a f

def Left (s : Scale) (x : Pack.Vec (Place A P R I)) := ∀ i, (m.gate s i).L (x i)
def Right (s : Scale) (y : Pack.Vec (Place A P R I)) := ∀ i, (m.gate s i).R (y i)
end Key

def primary (o : R) (b : Params A P) : Print A P R :=
  ⟨b.lamp,o,some b.knob⟩

def first (o : R) (b : Params A P) (i : I) : Key A P R I :=
  ⟨primary o b,some (.inl i)⟩

def later {n : Nat} (o : R) (b : Params A P) : Physical.Role n → Key A P R I
  | .ordinary _ => ⟨⟨none,o,none⟩,none⟩
  | .positive => ⟨⟨b.lamp,o,none⟩,none⟩
  | _ => ⟨primary o b,some (.inr b.index)⟩

end
end GSH.GuardBook

