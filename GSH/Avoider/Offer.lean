module

public import GSH.Avoider.Transmit

@[expose] public section

/-!
The two uses of clearance. A changed tuple supersedes an alleged
earlier proposal at a receiving chart. A disagreement in the two
physical tests acts directly on the true chart and requires no
agreement of histories or earlier records.
-/
set_option autoImplicit false
namespace GSH.Avoider.Chart
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {C F : Chart d M V}
  {T : Action α M V} {c t l z b : Nat} {S J Q : Probe V}
  {left right h : Claim M V}

def offered (C : Chart d M V) (c : Nat) (h : Claim M V) (Q : Probe V) :=
  C.clear c h.want.packet.bit (3*d.H) ∧
  C.aim c h.want.packet Q.pos ∧ C.covered c h.want.packet.bit h.want.W Q.pos ∧
  Q.seen=h.want.packet.give ∧ Q.x=h.y

theorem Link.offered (view : Link C F t b l z)
    (lo : l≤c+d.lead) (room : c+d.L/10≤z) (hi : Q.pos≤z) :
    C.offered c h Q ↔ F.offered (c+t) h (Q.offset t) := by
  unfold Chart.offered
  rw [view.clearance lo room,view.aim lo hi,view.covered lo hi]
  rfl

theorem dispatch.previous (r : C.dispatch T S J h) : remembered J.seen h.past := by
  obtain ⟨B,n,_,_,record,rfl,_⟩ := r
  exact C.retained T record

theorem dispatch.scalar (r : C.dispatch T S J h) : J.x=h.x := by
  obtain ⟨_,_,_,_,_,_,_,eq,_⟩ := r
  exact eq.symm

theorem dispatch.history (r : C.dispatch T S J h) : J.seen=h.seen := by
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := r
  exact eq.symm

theorem dispatch.passes (r : C.dispatch T S J h) : J.seen.misses h.want.u := by
  obtain ⟨_,_,_,_,_,_,eq,_,good⟩ := r
  rwa [←eq]

namespace Valid
variable (ok : C.Valid)
include ok

theorem outgoing_site (site : C.site S.pos) (send : C.dispatch T S J h) :
    C.site J.pos := by
  obtain ⟨_,_,tr,_,_,rfl,_⟩ := send
  exact ok.tracked site tr

theorem changing (site : C.site J.pos) (lo : J.pos≤c) (hi : c≤J.pos+d.H)
    (value : J.x=left.x) (safe : J.seen.misses left.want.u)
    (offer : C.offered c right Q) (hit : Direct T left right (C.signal J.pos)) :
    C.jump J Q.pos ∧ C.pay T J Q.pos=Q := by
  obtain ⟨clear,target,tests,hist,answer⟩ := offer
  have clock := ok.tick _ site
  have steady := C.steady clear (φ:=C.theta J.pos) (by omega) (by omega)
  have ready : C.gate J := by
    unfold gate instruction
    rw [hit.1]
    exact safe
  have packet : (C.instruction J).packet=right.want.packet := by
    unfold instruction; rw [hit.1]
  have forecast : (C.instruction J).W=right.want.W := by
    unfold instruction; rw [hit.1]
  have bit : C.bit J.pos=right.want.packet.bit := congrArg Packet.bit packet
  refine ⟨⟨ready,?_,?_⟩,?_⟩
  · unfold aim advance
    rw [packet,←steady]
    exact target
  · unfold covered advance
    rw [bit,forecast,←steady]
    exact tests
  rw [C.direct_pay T hit value]
  exact Probe.ext rfl hist.symm answer.symm

theorem changed (site : C.site J.pos) (lo : J.pos≤c) (hi : c≤J.pos+d.H)
    (value : J.x=h.x) (safe : J.seen.misses h.want.u) (old : remembered J.seen h.past)
    (offer : C.offered c h Q) (hit : Direct T h h (C.signal J.pos)) :
    C.resolve T J h.past Q := by
  obtain ⟨jump,pay⟩ := ok.changing site lo hi value safe offer hit
  rw [C.no_collect T (C.no_residual T jump.1 old),←pay]
  exact C.jumpReach T jump

theorem disagree (site : C.site S.pos) (lo : J.pos≤c) (hi : c≤J.pos+d.H)
    (send : C.dispatch T S J left) (offer : C.offered c right Q)
    (hit : Direct T left right (C.signal J.pos)) :
    C.Reach T S Q := by
  obtain ⟨jump,pay⟩ := ok.changing (ok.outgoing_site site send)
    lo hi send.scalar send.passes offer hit
  obtain ⟨_,_,tr,_,_,rfl,_⟩ := send
  have path := ok.gate_real site tr jump.1
  rw [←pay]
  exact path.trans (C.jumpReach T jump)

theorem agree (site : C.site S.pos) (honest : C.Honest z) (laws : C.Laws T)
    (send : C.dispatch T S J h) (fresh : J.pos<z) (after : J.pos<Q.pos) :
    C.resolve T J h.past Q ↔ C.Reach T S Q := by
  obtain ⟨_,_,tr,safe,record,rfl,_⟩ := send
  exact ok.resolution site honest laws tr fresh safe record after

theorem schedule (site : C.site S.pos) (path : C.Reach T S Q)
    (far : C.cost S.pos+110*d.G≤C.cost Q.pos) :
    ∃ J h, C.dispatch T S J h ∧ J.pos+d.G≤Q.pos ∧ Q.pos<J.pos+d.L/10 ∧
      ∀ c, J.pos≤c → c≤J.pos+d.H → C.offered c h Q := by
  obtain ⟨B,n,h,tr,safe,record,history,value,new,answer,ready,all,step,limit⟩ :=
    ok.prepare site path far
  refine ⟨_,h,⟨B,n,tr,safe,record,rfl,history,value,new⟩,step,limit,?_⟩
  intro c lo hi
  obtain ⟨clear,aim,cover⟩ := all c lo hi
  exact ⟨clear,aim,cover,ready.symm,answer.symm⟩
end Valid
end
end GSH.Avoider.Chart
