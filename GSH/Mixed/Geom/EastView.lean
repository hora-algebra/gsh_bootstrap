module

public import GSH.PortCharts.Offset

@[expose] public section

/-! A future list only needs the advertised east and column values.
Equality of the whole port descriptor would demand an exact copy
of the unrelated entry trim and administrative fields. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V Aux : Type} {g : RawScale} {R : Raw A g}
    {C : Code A M} {s : GSH.Sites.Scale} {L n b : Nat}
    {p : Param} {U : GSH.Beacon.Tables p} {D : GSH.Beacon.Ports U n}
    {T : Action A M V}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {J : Dispatching F} {E : Ledger F}
    {a c z : PortRef A M V D b Aux g.d}
    {t t' x y v u : Incidence.Program A M V D b Aux g.d}
    {w : Journal A M (Record D M V b Aux) g.d}
    {i j k l m r q : Nat}
    {d : Bid p M V} {o : Ticket p M V}

open Journal Hot

open GSH.Bidding
variable {S S₁ : RegisterState A M V D b Aux g.d}
    {A₀ A₁ : Solicits p} {δ δ' : Int}
    {h : Replacement p} {m₀ : Mandate p M V}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {W : Lens} {y₀ q₀ r₀ : Int} {brief : Option Int}
    {cut : Nat} {t₀ : Int}


namespace PortPack
open Beacon
variable {k₀ i₀ m₀' r₀' : Nat}


structure EastView (E : Ledger F)
    (w : Journal A M (Record D M V b Aux) g.d)
    (t : Incidence.Program A M V D b Aux g.d)
    (i k m : Nat) (Δ : Int) : Prop where
  ok : Almanac.permitted L w
  low : ∀ z : PortRef A M V D b Aux g.d, z.Known L (erase w) →
    i<z.output → close F w m i (z.atSlot s) →
    ∃ z', PortPack.low F t m k z' ∧ EAt U Δ z'.ahead z.ahead ∧ ColumnsAt U Δ z'.column z.column
  live : ∀ j, i+s.δ+250*s.R<j → Alive (F.changed w) j → close F w m i j →
    ∃ u, raw F t m k u ∧ (u:Int)+Δ=j
  settled : ∀ j, i<j → Attend (F.changed w) j → close F w m i j →
    block (F.changed w) i+E.times.near<block (F.changed w) j →
    ∃ u, raw F t m k u ∧ ColumnsAt U Δ (E.voice.column t u) (E.voice.column (erase w) j)


theorem EastView.prepared (e : EastView E w t i k₀ (budget p l E.radius) δ)
    (near : distance ((F.line t).clock s.δ k) ((F.line t).clock s.δ k₀) (3000*s.δ))
    (h : Replacement p) (r : Nat) :
    East (listAt E l t k h r) E w i (budget p l E.radius) δ where
  ok := e.ok
  low z hz lt close := by
    obtain ⟨z₁,entry,e₁⟩ := e.low z hz lt close
    have q : PortPack.low F t (budget p (l+3) E.radius) k z₁ := by
      rw [margin];exact slide_low entry near
    have eq : EAt U δ (z₁.saved.ahead z₁.kind (z₁.left-0)) z.ahead := by
      rw [Int.sub_zero]
      exact e₁.1
    exact ⟨⟨_,⟨_,q,rfl⟩,eq⟩,_,.inl ⟨_,q,rfl⟩,by rw [←Int.add_zero δ]; exact mapped e₁.2 0⟩
  live j lt a close := by
    obtain ⟨z,entry,eq⟩ := e.live j lt a close
    have q : raw F t (budget p (l+3) E.radius) k z := by
      rw [margin];exact slide_raw entry near
    exact ⟨z,q,by dsimp only;omega⟩
  settled j lt a close far := by
    obtain ⟨z,entry,eq⟩ := e.settled j lt a close far
    have q : raw F t (budget p (l+3) E.radius) k z := by
      rw [margin];exact slide_raw entry near
    exact ⟨_,.inr ⟨_,q,rfl⟩,by rw [←Int.add_zero δ];exact mapped eq 0⟩


end PortPack

end
end GSH.Mixed.Cold


