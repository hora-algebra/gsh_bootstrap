module

public import GSH.Orbit.Bands

@[expose] public section

/-!
Distant references are unique over the entire ordinary
attempt. The modular coarse choice can therefore precede the
fine movement, the angular witness and all row selection.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

open Mix.Residues
variable {L : Lamp A} {a : Factors L} {u : Demand a}


structure Cohort (u : Demand a) (f : Line A) (d : Int) (E : Int → Prop) : Prop where
  defined : ∀ x, E x → L.definedAt f x
  nearby : ∀ x y, E x → E y → x≤y+2*d
  small : ∀ x y, E x → E y → x<y+u.before ∧ x<y+u.after

structure Coarse (u : Demand a) (f : Line A) (E : Int → Prop) (k : Int) : Prop where
  hit : ∀ c z t, E c → Readings L f c z t →
    ∀ y, y%(a.F*a.P)=k%(a.F*a.P) → y≤c ∧ c≤y+L.k →
    (c+u.after≤t → Carry.Close a.F (t-c) u.far L.k) ∧
    (z+u.before≤c → Carry.Close a.P (c-z) u.prior L.k)

variable {E : Int → Prop}

theorem Cohort.coarse (h : Cohort u f d E) : ∃ k, Coarse u f E k := by
  let west (z : Int) : Prop := ∃ c t, E c ∧ Readings L f c z t ∧ z+u.before≤c
  let east (t : Int) : Prop := ∃ c z, E c ∧ Readings L f c z t ∧ c+u.after≤t
  obtain ⟨z,prior⟩ := common_reference (E:=west) (f:=id) (by
    rintro x y ⟨v,t,a,e,b⟩ ⟨w,t',g,i,k⟩
    exact past_far e.west i.west ⟨(h.small _ _ a g).1,(h.small _ _ g a).1⟩ b k)
  obtain ⟨t,future⟩ := common_reference (E:=east) (f:=id) (by
    rintro x y ⟨v,z,a,e,b⟩ ⟨w,z',g,i,k⟩
    exact future_far e.east i.east ⟨(h.small _ _ a g).2,(h.small _ _ g a).2⟩ b k)
  obtain ⟨k,v⟩ := u.rough z t
  refine ⟨k,⟨?_⟩⟩
  intro c i j b e x q band
  constructor
  · intro a
    have s : j=t := future _ ⟨c,i,b,e,a⟩
    rw [s]
    exact future_coarse (v x q).1 band
  intro a
  have s : i=z := prior _ ⟨c,j,b,e,a⟩
  rw [s]
  exact past_coarse (v x q).2 band

theorem Cohort.attempt (h : Cohort u f d E) (pd : 0<d)
    {k : Int} (v : Coarse u f E k) (p : Bands.Trial L.m L.b)
    (all : ∀ x, p.candidate x → E x)
    (width : ∀ x y, p.candidate x → p.candidate y → x+3*L.b+2<y+L.B)
    (move : ∀ x, p.candidate x → ∃ y, y%(a.F*a.P)=k%(a.F*a.P) ∧ y≤x ∧ x≤y+L.k) :
    ∃ x, p.candidate x ∧ u.Passes d L.m f x := by
  have sw : Span L f p := ⟨fun x m => h.defined x (all x m),width⟩
  apply sw.active u pd (fun x y e b => h.nearby _ _ (all x e) (all y b))
  intro x z t inP e
  obtain ⟨y,m,b⟩ := move x inP
  exact v.hit x z t (all x inP) e y m b

end GSH.Orbit
