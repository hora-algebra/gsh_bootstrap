module

public import GSH.Orbit.Extra

@[expose] public section

/-!
A geometric sweep can be used on either a literal aperture or
a representative of a periodic token. The virtual restriction
can be charged here or, for a token, deferred to the final
selection of a copy.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix Mix.Period Mix.Runs Mix.Microscopic High
variable {A : Type} {f g h : Line A} {a b p q l r x y z t i c d : Int}

open Mix.Residues
variable {L : Lamp A} {a : Factors L} {u : Demand a}


structure Span (L : Lamp A) (f : Line A) (p : Bands.Trial L.m L.b) : Prop where
  defined : ∀ x, p.candidate x → L.definedAt f x
  narrow : ∀ x y, p.candidate x → p.candidate y → x+3*L.b+2<y+L.B

namespace Span
variable {p : Bands.Trial L.m L.b}

theorem select (s : Span L f p) (u : Demand a)
    {E : Int → Prop} (spread : Spaced E L.B) :
    ∃ x z t, p.candidate x ∧ Readings L f x z t ∧ u.exacts x z t ∧
      L.m<(t-x)%L.b ∧ L.clean f x ∧
      ∀ y, E y → ¬(x-3*L.b≤y ∧ y≤x) := by
  have values : ∀ x, ∃ v : Int × Int, p.candidate x → Readings L f x v.1 v.2 := by
    intro x
    by_cases h : p.candidate x
    · obtain ⟨z,t,e⟩ := s.defined x h
      exact ⟨(z,t),fun _ => e⟩
    exact ⟨(0,0),fun c => (h c).elim⟩
  obtain ⟨v,e⟩ := Classical.axiomOfChoice values
  let t : Microscopic.Sweep p := ⟨L.B,L.left f,L.right f,E,fun x => (v x).1,
    fun x => (v x).2,fun x b => (e x b).west,fun x b => (e x b).east,
    L.bwd f,L.fwd f,spread,s.narrow⟩
  obtain ⟨ψ,rule⟩ := u.rule
  obtain ⟨x,h,eq,pass,clear,safe⟩ := t.select L.pos L.stride a.pair ψ
  exact ⟨x,_,_,h,e x h,rule _ _ _ eq,pass,
    fun z a b => clear z a (by omega),fun z a b => safe z a (by omega)⟩

theorem active (s : Span L f p) (u : Demand a) (pd : 0<d)
    (near : ∀ x y, p.candidate x → p.candidate y → x≤y+2*d)
    (far : ∀ x z t, p.candidate x → Readings L f x z t →
      (x+u.after≤t → Carry.Close a.F (t-x) u.far L.k) ∧
      (z+u.before≤x → Carry.Close a.P (x-z) u.prior L.k)) :
    ∃ x, p.candidate x ∧ u.Passes d L.m f x := by
  have ext := Prefixes.spaced (Q:=L.left) (f:=f) L.bwd (by omega : 4*d≤5*d) near
  obtain ⟨x,z,t,h,r,e,g,v,past⟩ := s.select u ext
  refine ⟨x,h,z,t,r,⟨e,far _ _ _ h r⟩,v,?_,?_⟩
  · intro t' b _
    rwa [Aligned.next_unique b r.east]
  rintro ⟨g,p,w,a,l,u,m⟩
  exact past w ⟨x,g,p,h,a,m⟩ ⟨l,u⟩

end Span
end GSH.Orbit
