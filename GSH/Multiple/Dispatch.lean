module

public import GSH.Multiple.Lists

@[expose] public section

/-!
Public interface for §7.6. Enlarge the demand by a finite pair of
membership predicates before constructing any modules. Checking
a right tuple against one plausible agreeing left then verifies
both predicates without reducing coverage.
-/
set_option autoImplicit false
namespace GSH.Multiple
open Pack Stages
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}

structure Dispatch (E : Fin s → Type) (D : Demand s) (δ : Int) (k c : Nat)
    extends Stages.Report E D δ k c where
  lists : Words part → Lists E k
  proposed : Tag part → Lists E k
  short : ∀ z w, Mix.Small (lists z w) (1+4*s)
  provided : ∀ {t x y}, L t x → R t y → lists (valSum x y)=proposed t
  priority : ∀ {t u x y z}, t≠u → L t x → R u y →
    (∀ j, Close ((base part).B j) (narrow δ) (x j+y j) (z j)) →
    lists z false (⟨t.1,label t.1 t.2⟩,⟨u.1,label u.1 u.2⟩)
  nested : ∀ {x z p}, (∀ j, Close ((base part).B j) (narrow δ) (x j) (z j)) →
    lists x false p → lists z true p

theorem propositions : Listed Prop := by
  refine ⟨[True,False],?_⟩
  intro p
  by_cases h : p
  · simp [h]
  · simp [h]

def richer (E : Fin s → Type) (k : Nat) (D : Demand s) : Demand s :=
  fun i h => D i h × Lists E k

theorem finite_lists (he : ∀ i, Listed (E i)) (k : Nat) : Listed (Lists E k) := by
  have all := alphabet_listed he k
  exact listed_pi bools (fun _ => listed_pi (all.prod all) (fun _ => propositions))

namespace Built
variable (a : Built E (richer E k D) δ k c)

def proposed (t : Tag a.p) : Lists E k := ((a.stage t.1).aux t.2).2

def check (t : Tag a.p) (y : Words a.p) :=
  a.tower.R t y ∧ ∃ x, a.tower.L t x ∧ a.lists (valSum x y)=a.proposed t

theorem provided {t : Tag a.p} {x y : Words a.p} (l : a.tower.L t x)
    (r : a.check t y) : a.lists (valSum x y)=a.proposed t := by
  obtain ⟨ok,x',seen,eq⟩ := r
  exact (invariant (a:=a) l seen ok).trans eq

noncomputable def issue : Dispatch E D δ k c where
  part := a.p
  label := fun i => (a.stage i).lab
  aux := fun i t => ((a.stage i).aux t).1
  copy := fun i => (a.stage i).copy
  claim := a.tower.claim
  read := a.tower.read
  L := a.tower.L
  R := a.check
  lb := Tower.lb
  rb := fun r => Tower.rb r.1
  foreign := fun h => h.2.2
  agree := fun l r => Tower.agree l r.1
  cross := fun n g r e => Tower.cross n g r.1 e
  cover := by
    intro z ok i e d v js len
    obtain ⟨t,x,y,lab,aux,copy,l,r,eq,fix⟩ := a.tower.cover z ok i e (d,a.lists z) v js len
    have prop : a.proposed ⟨i,t⟩=a.lists z := congrArg Prod.snd aux
    exact ⟨t,x,y,lab,congrArg Prod.fst aux,copy,l,
      ⟨r,x,l,by erw [eq,prop] <;> rfl⟩,eq,fix⟩
  lists := a.lists
  proposed := a.proposed
  short := a.short
  provided := fun l r => a.provided l r
  priority := fun n g r e => caught (a:=a) n g r.1 e
  nested := fun e p => Built.nested (a:=a) e p

end Built

theorem dispatch (he : ∀ i, Listed (E i)) (hd : ∀ i h, Listed (D i h))
    (p : 0<δ) (k c : Nat) : Nonempty (Dispatch E D δ k c) := by
  obtain ⟨a⟩ := build (D:=richer E k D) he (fun i h => (hd i h).prod (finite_lists he k)) p k c
  exact ⟨a.issue⟩

end GSH.Multiple
