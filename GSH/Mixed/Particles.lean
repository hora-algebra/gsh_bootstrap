module

public import GSH.Mixed.Split

@[expose] public section

/-!
A closure argument for admissible histories. The set of
unfinished initial factors is kept simultaneously, with no
bound on the number or length of complete factors.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A : Type}

inductive Pieces (p : List A → Prop) : List A → Prop
  | nil : Pieces p []
  | cons {x y} : x≠[] → p x → Pieces p y → Pieces p (x++y)

namespace Pieces
variable {p : List A → Prop} {x y : List A}

theorem join (h : p x) (t : Pieces p y) : Pieces p (x++y) := by
  by_cases e : x=[]
  · simpa [e] using t
  exact .cons e h t

theorem split {a : A} :
    Pieces p (a::x) ↔ ∃ y z, x=y++z ∧ p (a::y) ∧ Pieces p z := by
  constructor
  · intro h
    have reveal {u : List A} (n : u≠[]) (h : Pieces p u) :
        ∃ t s, u=t++s ∧ t≠[] ∧ p t ∧ Pieces p s := by
      cases h with
      | nil => contradiction
      | cons e b c => exact ⟨_,_,rfl,e,b,c⟩
    obtain ⟨t,s,eq,ne,y,z⟩ := reveal (by simp) h
    cases t with
    | nil => contradiction
    | cons c t =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      exact ⟨t,s,h,y,z⟩
  · rintro ⟨y,z,rfl,h,k⟩
    exact join h k

end Pieces

namespace Capsule
variable (C : Capsule A) (p : List A → Prop)

def parts (x : List A) (s : C.State) :=
  ∃ y z, x=y++z ∧ s=C.read y ∧ Pieces p z

def met (s : C.State) := ∃ x, C.read x=s ∧ p x

def accepted (a : A) (b : C.State → Prop) :=
  ∃ s, b s ∧ C.met p (C.add a s)

theorem accept_iff (h : C.Holds p) (a : A) (x : List A) :
    C.accepted p a (C.parts p x) ↔ Pieces p (a::x) := by
  rw [Pieces.split]
  constructor
  · rintro ⟨_,⟨y,z,e,rfl,t⟩,w,l,k⟩
    exact ⟨y,z,e,h (y:=a::y) l ▸ k,t⟩
  · rintro ⟨y,z,e,l,t⟩
    exact ⟨_,⟨y,z,e,rfl,t⟩,a::y,rfl,l⟩

def closure : Capsule A where
  State := Prop × (C.State → Prop)
  small := PacketSpec.props.prod (sets C.small)
  nil := (True,fun s => s=C.nil)
  add a u :=
    let ok := C.accepted p a u.2
    (ok,fun s => (ok ∧ s=C.nil) ∨ ∃ t, u.2 t ∧ s=C.add a t)

theorem closure_read (h : C.Holds p) (x : List A) :
    (C.closure p).read x=(Pieces p x,C.parts p x) := by
  induction x with
  | nil =>
    change (True,fun s => s=C.nil) = _
    refine Prod.ext (propext ⟨fun _ => .nil,fun _ => trivial⟩) ?_
    funext s
    apply propext
    constructor
    · intro e; exact ⟨[],[],rfl,e,.nil⟩
    · rintro ⟨y,z,t,g,_⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp t.symm
      exact g
  | cons a x ih =>
    rw [read_cons,ih]
    have r := C.accept_iff p h a x
    refine Prod.ext (propext r) ?_
    funext s
    apply propext
    constructor
    · rintro (⟨v,b⟩|⟨_,⟨y,z,e,rfl,k⟩,w⟩)
      · exact ⟨[],a::x,rfl,b,r.mp v⟩
      exact ⟨a::y,z,congrArg (List.cons a) e,w,k⟩

    · rintro ⟨y,z,e,l,k⟩
      cases y with
      | nil => exact .inl ⟨r.mpr (e.symm ▸ k),l⟩
      | cons b y =>
        obtain ⟨rfl,t⟩ := List.cons.inj e
        exact .inr ⟨_,⟨y,z,t,rfl,k⟩,l⟩

end Capsule

namespace Observable
variable {p : List A → Prop}

theorem pieces (hp : Observable p) : Observable (Pieces p) := by
  obtain ⟨C,h⟩ := hp
  refine ⟨C.closure p,?_⟩
  intro x y e
  rw [C.closure_read p h,C.closure_read p h] at e
  exact congrArg Prod.fst e

end Observable
end
end GSH.Mixed.Cold
