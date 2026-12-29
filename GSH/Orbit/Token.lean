module

public import GSH.Orbit.Cohort

@[expose] public section

/-!
Ordinary late token choices. The physical word may differ from
the pilot away from the collars. This proof only uses equalities
on the indicated interval. The virtual restriction is accounted
for separately because its range d can be larger than the pilot.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

open Mix.Residues
variable {L : Lamp A} {a : Factors L} {u : Demand a}

variable {D w v : Int}

def Demand.Late (u : Demand a) (d : Int) (f : Line A) (c : Int) :=
  ∃ z t, Readings L f c z t ∧ u.meets c z t ∧ L.clean f c ∧ L.reject d L.m f c

theorem Demand.Late.passes (h : u.Late d f x) (safe : L.virtualPast d f x) :
    u.Passes d L.m f x := by
  obtain ⟨z,t,v,m,e,g⟩ := h
  exact ⟨z,t,v,m,e,g,safe⟩

theorem Demand.Late.loss (pd : 0<d) {E : Int → Prop}
    (near : ∀ x y, E x → E y → x≤y+2*d) (ok : ∀ x, E x → u.Late d f x) :
    Small (fun x => E x ∧ Prefixes.fails L.left f d (5*d) L.b x) (L.k+3*L.b+1).toNat := by
  apply Prefixes.loss L.past (Int.le_of_lt L.kp) (Int.le_of_lt L.bp) (by omega) near
  intro x e
  obtain ⟨_,_,_,_,yes,_⟩ := ok _ e
  exact yes

theorem local_reading (p : Least q f) (mark : L.B≤q) (x : Int) :
    ∃ z t, Readings L f x z t ∧ x-z<q ∧ t-x<q := by
  obtain ⟨t,v,d⟩ := L.triggered p mark x
  obtain ⟨j,e⟩ := (L.dichotomy p).mpr mark
  obtain ⟨i,lo,hi,h⟩ := in_band p.1 (x-q+1) j
  have seen : L.left f i := by rw [(L.periodic p.2.1).1.value h];exact e
  obtain ⟨m,wm,c,b⟩ := Runs.earliest (l := -x)
    (P:=fun t => L.left f (-t)) ⟨-i,by omega,by simp [seen]⟩
  have stop : m≤ -i := Classical.byContradiction
    (fun a => b (-i) (by omega) (by omega) (by simp [seen]))
  refine ⟨-m,t,⟨⟨c,by omega,?_⟩,v⟩,by omega,d⟩
  intro r a z
  exact Classical.byContradiction
    (fun u => b (-r) (by omega) (by omega) (by simp [a]))

structure Token (u : Demand a) (f g : Line A) (q d l r w α : Int) : Prop where
  use : ∀ x, x%q=(w+α)%q → x%a.total=(w+α)%a.total →
    l≤x-q-L.k-3*L.b → x+q+L.k≤r → u.Late d f x

theorem Stretch.noPilot (s : Stretch L f g q d l r) (h : q<L.B)
    (u : Demand a) (w : Int) : ∃ α, 0≤α ∧ α<a.total ∧ Token u f g q d l r w α := by
  obtain ⟨x,x₀,x₁,z,t,e⟩ := s.seen h
  obtain ⟨b,ok⟩ := u.achieve z t
  obtain ⟨v,val,avoids⟩ := a.c₅.crt b (t-(L.m+1))
  obtain ⟨c,lo,hi,y⟩ := in_band a.big w v
  refine ⟨c-w,by omega,by omega,⟨?_⟩⟩
  intro i _ eq lower upper
  rw [show w+(c-w)=c by omega,y] at eq
  have p := s.least.1
  have := L.bp
  have empty := blank s.least h s.pure
  have now := empty.same e x₀ x₁ (show l+L.k≤i by omega) (by omega)
  refine ⟨z,t,now,ok _ ((down eq a.base).trans val),
    empty.clear (by omega) (by omega),?_⟩
  intro j g _
  have ph := (down eq a.stride).trans avoids
  rw [Aligned.next_unique g now.east,Int.sub_emod,ph,←Int.sub_emod,
    show t-(t-(L.m+1))=L.m+1 by omega,Int.emod_eq_of_lt (by have := L.pos;omega) L.stride]
  omega

end GSH.Orbit
