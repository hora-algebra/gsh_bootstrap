module

public import GSH.Bidding.Size

@[expose] public section

/-! Quantitative bound across every spare simultaneously.
One last endpoint can be included even if the chart has stopped. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y E Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
namespace Screen
variable {H : Screen t L} {J : Register t L} {miss : Nat → Prop}

def opening (H : Screen t L) (a : PortRef A M V D b Aux g.d) := ∃ c, H.ask a c

theorem limited {n₀ : Nat} (large : 3*g.d<L) (bound : Mix.Small H.opening n₀) :
    Mix.Small (fun x => H.onWest x ∨ H.onEast x) (n₀*(1+1)) := by
  have choices : ∀ a, H.opening a →
      Mix.Small (fun x => ∃ c, H.ask a c ∧ a.item c=x) (1+1) := by
    intro a _
    have ident : Mix.Small (fun x => a.item a=x) 1 :=
      Mix.Small.unique fun _ _ x y => x.symm.trans y
    have other : Mix.Small (fun x => ∃ c, a.Mate c L t ∧ a.item c=x) 1 := by
      apply Mix.Small.unique
      rintro x y ⟨c,v,rfl⟩ ⟨l,u,rfl⟩
      rw [v.unique_right large u]
    apply (ident.or other).implies
    rintro _ ⟨c,⟨⟨_,rfl⟩|m,_⟩,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,m,rfl⟩
  apply (bound.bind choices).implies
  rintro x (⟨a,c,e,_,_,rfl⟩|⟨a,c,e,_,_,rfl⟩) <;> exact ⟨a,⟨c,e⟩,c,e,rfl⟩

def cap (h : Nat) := (2*Opportunity.radius h+1+1)*(1+1)

structure Timed (H : Screen t L) (F : Almanac T R s C L (Record D M V b Aux))
    (h i : Nat) : Prop where
  near : ∀ a, H.opening a → distance i (bill F t a.output) (Opportunity.radius h*s.δ)
  last : ∀ a c, H.opening a → H.opening c → F.stop t≤a.atSlot s → F.stop t≤c.atSlot s → a=c

theorem Timed.fits (ok : Tape.WellFormed L t) (large : 3*g.d<L) (time : H.Timed F h i)
    (bound : cap h≤p.B) : Mix.Small (fun x => H.onWest x ∨ H.onEast x) p.B := by
  have e : Mix.Small (fun a => H.opening a ∧ F.stop t≤a.atSlot s) 1 :=
    Mix.Small.unique fun _ _ x y => time.last _ _ x.1 y.1 x.2 y.2
  apply Mix.Small.mono _ bound
  apply limited large
  apply ((slotSize (r:=Opportunity.radius h) (i:=i) F ok (by omega)).or e).implies
  rintro a z
  by_cases k : F.stop t≤a.atSlot s
  · exact .inr ⟨z,k⟩
  exact .inl ⟨⟨z.choose_spec.1.ends.1,Nat.lt_of_not_ge k⟩,time.near _ z⟩

def views (H : Screen t L) (visible : Int → Int → Prop) :
    Dispatch.Clock.Views D := ⟨visible,fun _ => H.onWest,fun _ => H.onEast,fun _ => H.middle⟩

variable {a₀ : Orbit.Factors B} {C₀ : Dispatch.Clock D a₀}
  {f : High.Line A} {d₀ j₀ : Int} {I : Dispatch.Instructions D M V}
  {Q : Fin n → Int → Prop} {visible : Int → Int → Prop}
  {O : Dispatch.Lists p}

theorem bounded (S : C₀.Spares I.requests f δ d₀ j₀ Q)
    (few : Mix.Small (fun x => H.onWest x ∨ H.onEast x) p.B)
    (visible : Int → Int → Prop) (seen : Mix.Small (fun t => ∃ s, visible (S.spot s) t) p.B) :
    S.Limited (H.views visible) :=
  ⟨seen, few.implies (fun _ h => .inr h.choose_spec), few.implies (fun _ h => .inl h.choose_spec)⟩

theorem watches (S : C₀.Spares I.requests f δ d₀ j₀ Q)
    (e : H.Over J miss r h i) (old : O.back=H.backs) (new : O.ahead=H.fronts) :
    (S.family (H.views visible) O x y).Observes J.book r h i :=
  e.observes _ fun _ => ⟨rfl,rfl,old,new,id⟩

end Screen
end
end GSH.Bidding
