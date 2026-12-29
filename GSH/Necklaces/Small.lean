module

public import GSH.GuardScale.Copies
public import GSH.Orbit.Canonical

@[expose] public section

/-!
Finite necklace and phase names sharing one bound. The
canonical orientation is independent of absolute position.
The phase of the cut is that of the currently exposed letter.
-/
set_option autoImplicit false
namespace GSH.Necklaces
noncomputable section
open Classical Mix.Period High
variable {A M V R : Type} {f g : Line A} {q v x y z Q d : Int}


abbrev Stamp (Q : Int) := Fin (Q.toNat+1)
abbrev Name (Q : Int) (A : Type) := Stamp Q × (Stamp Q → A)

def store (u : Int) (_h : 0≤u) (e : u≤Q) : Stamp Q :=
  ⟨u.toNat,by omega⟩

theorem stored (u : Int) (h : 0≤u) (e : u≤Q) : ((store u h e).val:Int)=u :=
  Int.toNat_of_nonneg h

theorem letters (ha : Listed A) (Q : Int) : Listed (Name Q A) :=
  (Listed.fin _).prod (Stages.listed_pi (Listed.fin _) (fun _ => ha))

structure Short (Q q : Int) (f : Line A) : Prop where
  least : Least q f
  small : q≤Q

namespace Short
variable (s : Short Q q f) (t : Short Q v g)

def typeOf (s : Short Q q f) : Name Q A :=
  (store q (Int.le_of_lt s.least.1) s.small,fun i => Orbit.canon f i.val)

def phase (s : Short Q q f) (x : Int) : Stamp Q :=
  let p := Ordinary.rem s.least.1 (x-Orbit.origin f)
  store _ p.1 (Int.le_trans (Int.le_of_lt p.2) s.small)

def entry (s : Short Q q f) (x : Int) := (s.typeOf,s.phase x)

theorem size (h : s.typeOf=t.typeOf) : q=v := by
  have w := congrArg (fun i : Name Q A => (i.1.val:Int)) h
  simp only [typeOf,stored] at w
  exact w

theorem same_image (h : s.typeOf=t.typeOf) : Orbit.canon f=Orbit.canon g := by
  have e := s.size t h
  subst v
  funext x
  have p := Ordinary.rem s.least.1 x
  let i := store _ p.1 (Int.le_trans (Int.le_of_lt p.2) s.small)
  have c : Orbit.canon f i.val = Orbit.canon g i.val :=
    congrFun (congrArg Prod.snd h) i
  unfold i at c
  rwa [stored, (Orbit.canonical s.least).2.1.reduce, (Orbit.canonical t.least).2.1.reduce] at c

theorem offset (x : Int) : ((s.phase x).val:Int)=(x-Orbit.origin f)%q :=
  Int.toNat_of_nonneg (Ordinary.rem s.least.1 _).1

theorem exact (h : s.entry x=t.entry y) : shift f x=shift g y := by
  have e := s.size t (congrArg Prod.fst h)
  subst v
  have c := s.same_image t (congrArg Prod.fst h)
  have m := congrArg (fun i : Name Q A × Stamp Q => (i.2.val:Int)) h
  change ((s.phase x).val:Int)=((t.phase y).val:Int) at m
  rw [offset,offset] at m
  funext u
  have l : f (x+u)=Orbit.canon f (x-Orbit.origin f+u) := by
    rw [←Orbit.based,shift,show Orbit.origin f+(x-Orbit.origin f+u)=x+u by omega]
  have r : g (y+u)=Orbit.canon g (y-Orbit.origin g+u) := by
    rw [←Orbit.based,shift,show Orbit.origin g+(y-Orbit.origin g+u)=y+u by omega]
  rw [shift,shift,l,r,←c]
  exact (Orbit.canonical s.least).2.1.value (Mix.Residues.congr_add m rfl)

theorem congr (e : x%q=y%q) : s.phase x=s.phase y := by
  apply Fin.ext
  have m : ((s.phase x).val:Int)=((s.phase y).val:Int) := by
    rw [offset,offset,Int.sub_emod,e,←Int.sub_emod]
  omega

theorem detect (e : s.phase x=s.phase y) : x%q=y%q :=
  Orbit.coord s.least (s.exact s (x:=x) (y:=y) (congrArg (Prod.mk s.typeOf) e))

include s
theorem shifted (c : Int) : Short Q q (shift f c) :=
  ⟨Orbit.primitive s.least c,s.small⟩

theorem same (c : Int) : (s.shifted c).typeOf=s.typeOf := by
  unfold typeOf
  rw [Orbit.static]

theorem move (c x : Int) : (s.shifted c).phase x=s.phase (c+x) := by
  apply Fin.ext
  have e : (((s.shifted c).phase x).val:Int)=((s.phase (c+x)).val:Int) := by
    rw [offset,offset,Int.sub_emod (c+x),←Orbit.transport s.least c,←Int.sub_emod]
    congr 1
    omega
  omega

theorem static (c x : Int) : (s.shifted c).entry x=s.entry (c+x) := by
  rw [entry,entry,s.same,s.move]

end Short
end
end GSH.Necklaces

