module

public import GSH.Coarse.Mismatch

@[expose] public section

/-!
At a fixed position every surviving left tag has an opposite
witness, and every admitted right has one by definition. Distinct
tags with such witnesses are separated at the original tolerance.
-/
set_option autoImplicit false
namespace GSH.Coarse.Place
open GSH.Ordinary Pack Stages Multiple

variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    {G : Dispatch E D δ k c} {P : Place G}
    {t u : P.T} {a a' b b' α α' β β' r z ε : Int}

theorem collision (pos : 0≤r) (wide : r+4≤δ) (diff : t≠u)
    (l : P.L t α a) (h : P.R u β b) (ok : Digit P.W.N z)
    (close : Close P.W.N r (a+b) z) :
    P.read z=some (P.label t,P.label u) := by
  obtain ⟨e,lo,hi,eq⟩ := close
  rw [Int.emod_eq_of_lt ok.1 ok.2] at eq
  obtain ⟨x,y,g,f,all⟩ := nearby pos l h lo hi eq.symm
  exact G.cross diff g f (fun j => loosen wide (all j))

theorem left_unique (pos : 0≤r) (wide : r+4≤δ)
    (l : P.L t α a) (l' : P.L u α' a') (h : P.R u β b)
    (near : Close P.W.N r a a') : t=u := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨ok,_,read,_,miss⟩ := accord l' h
  have mixed := collision pos wide ne l h ok (near.add_right b)
  exact (miss (P.label t)).2 (read.symm.trans mixed)

theorem right_unique (pos : 0≤r) (wide : r+4≤δ)
    (v : P.R t β b) (v' : P.R u β' b')
    (near : Close P.W.N r b b') : t=u := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨gv,a,x,y,ga,l,r,h,z,eq⟩ := v
  have left : P.L t a (P.value t x+a) := ⟨ga,x,l,rfl⟩
  have ok := accord left (β:=β) (b:=b) ⟨gv,a,x,y,ga,l,r,h,z,eq⟩
  have close := near.symm.add_right (P.value t x+a)
  rw [Int.add_comm b',Int.add_comm b] at close
  have mixed := collision pos wide ne left v' ok.1 close
  exact (ok.2.2.2.2 (P.label u)).1 (ok.2.2.1.symm.trans mixed)

end GSH.Coarse.Place
