module

public import GSH.Cove.Debit
public import GSH.Mixed.Records

@[expose] public section

/-! A history beginning with a nonpassive frame is clean
even at relative position zero, where there is neither an
earlier active output nor a nonempty administrative stamp. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace FirstSite
open Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
open GSH.Dispatch GSH.Recall
variable {g : RawScale} {s : GSH.Sites.Scale} {R : Raw A g} {C : Code A M}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {E I : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {u v x t y r t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}


theorem plain (T : Action A M V) (a : A) (yes : ActiveFrame L t [] f v)
    {i : Nat} (before : i<f.writing.length) :
    signal T a t i=(High.line a f.writing i,none) := by
  have e : t=f.emit++v := yes.text
  have off : ¬Active t i := by
    rintro ⟨k,j,y,r,h,_⟩
    rw [e] at h
    rcases h.split with ⟨_,h,_⟩|h
    · have := h.emit.1
      omega
    have := h.bounds.1
    rw [Frame.width_emit] at this
    omega
  rw [signal_ext off,e,(yes.valid.pure yes.active).2,List.append_assoc _ [f.closing]]
  unfold base
  rw [decorated_append]
  have eq : decorated T ([f.opening]++Tape.plain f.writing)=
      f.writing.map (fun x => (x,none)) :=
    decorated_plain (D:=Record D M V b Aux) (d:=g.d) T f.writing
  rw [eq,List.getElem?_append_left (by simpa only [List.length_map] using before),List.getElem?_map,List.getElem?_eq_getElem before]
  simp [High.line,List.getElem?_eq_getElem before]

theorem periodic (T : Action A M V) (a : A) (yes : ActiveFrame L t [] f v) :
    GSH.Sites.Per (signal T a t) 0 f.writing.length f.q.val := by
  intro i _ hi
  rw [plain T a yes hi,plain T a yes (by omega)]
  exact congrArg (fun x => (x,none)) (yes.valid.periodic a i (Nat.zero_le _) hi)

end FirstSite
end
end GSH.Fixture

