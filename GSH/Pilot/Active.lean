module

public import GSH.Pilot.Tune

@[expose] public section

/-!
Once the ordinary apertures are known to lie in one narrow
cohort, all active copies are available at the same fine
label. The label may itself be selected after naming the rough
targets. No concrete coarse arm is used to compute the targets.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Orbit Pinning Pinning.Assembly Physical Stages High
open Mix.Residues
variable {A E : Type} {n k : Nat} {τ : Int} {P : Config E n τ}
    {B : Assembly P A k} {L : Lamp A} {a : Factors L}
    {u : Orbit.Demand a} {f g : Line A}
    {z x y d q p t₀ m₀ : Int} {j : P.J} {b : P.B}

variable {v : Int} {U V W : Int → Prop} {i : Fin P.copies}
    {l : P.L} {r : Role n} {D : B.Draft z r j b v} {R : Request D}

theorem hit (h : Tune P a) (pd : 0<d) (co : Orbit.Cohort u f d V)
    {t : Int} (rough : Orbit.Coarse u f V t) {o : Fin P.d}
    (fixed : ∀ t' : Int, (p+(P.D*t'+P.Y.N*o.val))%(a.F*a.P)=t%(a.F*a.P))
    (s : R.Sweep l i o)
    (all : ∀ t x y, R.Issued i t x y → V (p+x)) :
    ∃ t x y, R.Issued i t x y ∧ t.1=s.t ∧ u.Passes d L.m f (p+x) := by
  let tr := s.trial p L.pos L.bp h.weight
  have band (x : Int) (e : tr.candidate x) : Digit P.Y.N (x-p-s.base) := by
    obtain ⟨j,_,_,inside,_⟩ := e
    exact inside
  have covers (x : Int) (e : tr.candidate x) : V x := by
    obtain ⟨_,_,_,_,_,t,y,g,_⟩ := e
    have w := all t _ y g
    rwa [show p+(x-p)=x by omega] at w
  have narrow (x y : Int) (ex : tr.candidate x) (ey : tr.candidate y) :
      x+3*L.b+2<y+L.B := by
    obtain ⟨_,hi⟩ := band _ ex
    obtain ⟨lo,_⟩ := band _ ey
    have := h.narrow
    omega
  have shift (x : Int) (e : tr.candidate x) :
      ∃ y, y%(a.F*a.P)=t%(a.F*a.P) ∧ y≤x ∧ x≤y+L.k := by
    obtain ⟨lo,hi⟩ := band _ e
    have := h.reading
    exact ⟨p+s.base,fixed s.a,by omega,by omega⟩
  obtain ⟨x,⟨_,_,_,_,_,t,y,g,e⟩,fit⟩ := co.attempt pd rough tr covers narrow shift
  exact ⟨t,x-p,y,g,e,by rw [show p+(x-p)=x by omega];exact fit⟩

theorem active (h : Tune P a) (pd : 0<d) (co : Orbit.Cohort u f d V)
    {prot : Protection B W U} (use : R.Uses prot)
    (early : r=.ordinary ⟨R.hint,false⟩) (p : Int)
    (all : ∀ i t x y, R.Issued i t x y → V (p+x)) :
    ∃ (l : P.L) (o : Fin P.d), ∀ i : Fin P.copies, ∃ s : R.Sweep l i o,
      (∀ w, W w → ¬B.marked w s.t) ∧
      ∃ t x y, R.Issued i t x y ∧ t.1=s.t ∧ u.Passes d L.m f (p+x) := by
  obtain ⟨v,rough⟩ := co.coarse
  obtain ⟨o,base⟩ := h.pin p v
  obtain ⟨l,w⟩ := use.active early o
  refine ⟨l,o,?_⟩
  intro i
  obtain ⟨s,e⟩ := w i
  exact ⟨s,e,hit h pd co rough base s (all i)⟩

end GSH.Pilot
