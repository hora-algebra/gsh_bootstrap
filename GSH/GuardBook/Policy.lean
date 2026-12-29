module

public import GSH.GuardBook.Schema

@[expose] public section

/-!
A complete guard policy suitable as input to the angular
construction. The type of the alphabet for the basic coordinates
uses only the necklace cutoff and the projection of the primary.
-/
set_option autoImplicit false
namespace GSH.GuardBook
noncomputable section
open Classical
variable {A P R I : Type} {x y z u v h : Int}
variable {s : Scale} {i : I} {a : A} {p : P} {o : R}
open Pack Pinning
namespace Schema
variable (w : Schema A P R) (j : Stages.Part)
    {N c : Nat} {J : Type}


def protect (m : Key A P R j.T) (pin : Vec (Place A P R j.T) → Prop) :
    Coarse.Guard (w.block j).size where
  L := fun x => ∃ l, m.Left w.toScale l ∧ pin l ∧ (w.block j).enc l=x
  R := fun y => ∃ r, m.Right w.toScale r ∧ (w.block j).enc r=y
  bound := by
    rintro _ ⟨l,v,_,rfl⟩
    exact (w.block j).signed (left_range v)
  good := by
    rintro _ _ ⟨l,a,_,rfl⟩ ⟨r,b,rfl⟩
    rw [←LowPulse.Block.add]
    exact (w.block j).valid (united a b)

theorem success {m : Key A P R j.T} {pin : Vec (Place A P R j.T) → Prop}
    (h : Digit (w.block j).size z)
    (l r : Vec (Place A P R j.T)) (x : m.Left w.toScale l) (given : pin l)
    (y : m.Right w.toScale r) (eq : valSum l r=(w.block j).dec z) :
    Covers (w.protect j m pin) z :=
  ⟨_,_,⟨l,x,given,rfl⟩,⟨r,y,rfl⟩,
    by rw [←LowPulse.Block.add,eq,(w.block j).calculate h]⟩

theorem every (m : Key A P R j.T) :
    Full (w.protect j m (fun _ => True)) := by
  intro z h
  obtain ⟨l,r,x,y,eq⟩ := fill (m.gate w.toScale)
    ((w.block j).dec z) ((w.block j).reading z)
  exact w.success j h l r x trivial y eq

theorem uniform (o : R) (b : Params A P) (h : Digit (w.block j).size z) :
    ∃ v : w.C, ∀ t : j.T, Covers (w.protect j (first o b t) (Pins v)) z := by
  obtain ⟨c,a⟩ := records (s:=w.toScale) o b ((w.block j).dec z) ((w.block j).reading z)
  refine ⟨c,?_⟩
  intro t
  obtain ⟨l,r,x,k,y,eq⟩ := a t
  exact w.success j h l r x k y eq

def policy (N : Nat) (right : J → R) : Policy N J (Params A P) w.C where
  order := fun j => (w.block j).size
  positive := fun j => (w.block j).sp
  ordinary := fun j q o b => w.protect j (later (right o) b q) (fun _ => True)
  inner := fun j t o b k => w.protect j (first (right o) b t) (Pins k)
  rich := fun j _ _ _ => w.every j _
  complete := fun j o b _ h => w.uniform j (right o) b h
  dummy := Summary.zero w.toScale

end Schema
end
end GSH.GuardBook

