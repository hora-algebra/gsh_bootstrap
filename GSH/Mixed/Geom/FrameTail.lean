module

public import GSH.Mixed.Geom.FrameHead

@[expose] public section

/-! The restart changes the initial history of the frame. Its exact
emission and its following symbols through the first seal are retained. -/
set_option autoImplicit false
namespace GSH.Relocation
open GSH.Avoider GSH.Recall GSH.Mixed GSH.Mixed.Geom Geom.Tape GSH.Mixed.Cold
open scoped Classical
noncomputable section

variable {A M V Y : Type} {L : Nat} {g : RawScale} {T : Action A M V}
    {R : Raw A g} {s : GSH.Sites.Scale} {C : Code A M}
    {t u v w l r l' r' : Geom.Tape A M Y g.d} {a b i j k n m p₀ q z : Nat}
    {F : Almanac T R s C L Y} {f : Frame A M Y g.d}
    {i' j' k' q' n' m' fore aft : Nat}


open Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {d b₀ : Nat} {Aux : Type}
  {D : GSH.Beacon.Ports U d}
  {H : Almanac T R s C L (Record D M V b₀ Aux)}
  {P Q Z W X : Incidence.Program A M V D b₀ Aux g.d}
  {a₀ c₀ : PortRef A M V D b₀ Aux g.d}

variable {E I : Type} {K : Dispatch.Service T p}
    {P₀ : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P₀} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {w₀ : Journal A M (Record D M V b₀ Aux) g.d}
    {f₀ : Frame A M (Record D M V b₀ Aux) g.d}
    {t₀ u₀ v₀ : Incidence.Program A M V D b₀ Aux g.d}


open GSH.Fixture

theorem ReceiptV.spelling
    (m : ReceiptV H S reg step W (Z++(cutSeal Q).1) i i' (headAt P) (headAt Z) a₀ c₀)
    (h : ShortV H P Q W i a₀) (hist : History L Z)
    (active : ActiveFrame L W t₀ f₀ u₀) (eq : a₀=Cove.name t₀ f₀) :
    ∃ x, History L x ∧ t₀=P++x ∧ Q=x++f₀.emit++u₀ ∧ History L (Z++x) ∧
      c₀=Cove.name (Z++x) f₀ ∧
      Z++(cutSeal Q).1=Z++x++f₀.emit++PortFront.remaining f₀ u₀ := by
  obtain ⟨x,hx,id,tail⟩ := h.frame active eq
  have spell : Z++(cutSeal Q).1=Z++x++f₀.emit++PortFront.remaining f₀ u₀ := by
    rw [tail,List.append_assoc x,Tape.clear hx.2]
    change Z++(x++(cutSeal (f₀.emit++u₀)).1)=_
    rw [PortFront.first_seal]
    simp only [List.append_assoc]
  refine ⟨x,hx,id,tail,⟨hist.1.append hx.1,by rw [seals_append,hist.2,hx.2]⟩,?_,spell⟩
  apply m.entry.known.same (Cove.known active.active active.valid spell) H.length_pos
  have move := m.shift.output
  rw [eq,id] at move
  change endAt (P++x) f₀+headAt Z=c₀.output+headAt P at move
  change c₀.output=endAt (Z++x) f₀
  rw [endAt,head_advance] at move ⊢
  omega

end
end GSH.Relocation

