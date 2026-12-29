module

public import GSH.Mixed.Geom.AgeDrift

@[expose] public section

/-! Authorization of an entire unshifted replacement band.
The age chosen in the ordinary veto is not the age used for
the actual clock contact. -/
set_option autoImplicit false
namespace GSH.Startup
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles

open High Mix.Period
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}


def NearChoice (_B : Circuit γ C₀ N) (x : Int) (ρ : CountClock.Pitch π) (r n : Nat) :=
  (n:Int)<30*N.s.C ∨ N.backup n ∨ N.banOrd (((r:Int)-x)/ρ.q)

namespace Recovery
variable (h : Recovery F B W w t origin i x y ρ f r c G)
    (seat : Seated W F B)
include h seat

theorem contact (lane : InLane (F.actual t proof) W w o window origin i)
    (short : x≤i+100*(s.R:Int)) (first : y≤e)
    (next : e≤i+100*(s.R:Int)) (last : e+2*(g.d:Int)≤r)
    (choice : NearChoice B x ρ r (G.count R)) :
    ∃ dst : N.Receiver, dst.inc=none ∧
      directedAge R ρ.q.toNat (shift f r) r e=dst.age ∧
      N.Contact (G.count R) 0 (.short (G.leftAge R (localCut origin i e))) dst := by
  have := h.onset
  have := h.claim.early
  have loc := local_eq origin (i:=i) (z:=e) (by omega)
  let a := localCut origin i e
  have start : G.lo≤a := by unfold a;omega
  have limit : a+2*g.d≤G.hi := h.trace.front loc last
  obtain ⟨lo,lt,hi,gt⟩ := lane.signed h.trace.run start limit
    (by unfold a;omega) (by unfold a;omega)
  have eq := h.trace.run.split a
  have age := h.trace.age seat.pins.covariant
    (by have := h.trace.run.offset;have := h.trace.run.small;omega) loc
  have := W.wide
  have := g.positive
  have := seat.earlyLeft
  have early : G.leftAge R (localCut origin i e)≤π.Z := Int.le_trans lt seat.earlyLeft
  have fits : G.leftAge R (localCut origin i e)≤G.count R := by
    change G.leftAge R a≤_
    omega
  rcases choice with tiny|more
  · have eq₀ : directedAge R ρ.q.toNat (shift f r) r e=
        (G.count R:Int)-G.leftAge R a := by rw [←age];change G.rightAge R a=_;omega
    exact ⟨.short _,rfl,eq₀.trans (CountClock.Machine.Receiver.literal _ _).symm,
      N.short_available _ _ lo early fits tiny⟩
  rw [seat.raw.base] at gt
  have valid : (CountClock.Machine.Receiver.extra (M:=N) (G.rightAge R a)).valid := by
    rcases more with backup|lost
    · exact CountClock.Machine.backup_extra backup (by omega) hi gt
    have drift := h.drift seat lane.width (by omega) next short
    rw [h.trace.period] at drift
    change G.rightAge R a=_ at age
    rw [←age] at drift
    exact CountClock.Machine.ordinary_loss lost drift hi gt
  refine ⟨.extra (G.rightAge R a),rfl,?_,⟨lo,early⟩,valid,?_⟩
  · rw [CountClock.Machine.Receiver.other]
    exact age.symm
  rw [CountClock.Machine.Sender.literal,CountClock.Machine.Receiver.other,Int.zero_mul,
    Int.add_zero]
  exact eq

theorem quiet (lane : InLane (F.actual t proof) W w o window origin i)
    (short : x≤i+100*(s.R:Int)) (first : y≤e)
    (next : e≤i+100*(s.R:Int)) (last : e+2*(g.d:Int)≤r)
    (choice : NearChoice B x ρ r (G.count R)) :
    DirectedQuiet W ρ.q.toNat (shift f r) r e := by
  obtain ⟨dst,no,age,touch⟩ := h.contact seat lane short first next last choice
  exact seat.directed touch.receive no age

end Recovery
end
end GSH.Startup
