module

public import GSH.Mixed.ClockMatch

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec GSH.Avoider
open scoped Classical
noncomputable section

variable {α M D K Y J V : Type} {d : Nat} {p : Param} {T : Action α M V}
    {F : FrameTimes} {U : Beacon.Tables p} {G : Agenda T p D K Y J d}
    {B C : Booklet p K Y V} {t : Geom.Tape α M D d}
    {i j k m n : Nat} {q : Entry p.L K Y} {u : Y}
    {r : GSH.Pay.Answer K Y}

def Successful (B : Booklet p K Y V) (F : FrameTimes) (U : Beacon.Tables p)
    (target : K → Goal) (t : Geom.Tape α M D d)
    (cache : Tape K) (i j : Nat) (r : GSH.Pay.Answer K Y) :=
  (B.notice i).present ∧ (B.request i).valid ∧ (B.page F U).legal t i ∧
    Register.Immutable target (B.request i).order ∧
    (B.request i).pos=j ∧ (B.episode F U).Wins i ∧
    (B.request i).order.run p.L cache=some r

theorem Successful.at_now {target : K → Goal} {a : Tape K}
    (h : B.Successful F U target t a i j r) :
    B.atPoint F U i j := ⟨⟨h.1,h.2.1,h.2.2.2.2.2.1.toTimely⟩,h.2.2.2.2.1⟩

theorem Successful.wins {target : K → Goal} {a : Tape K}
    (h : B.Successful F U target t a i j r) : (B.episode F U).Wins i := h.2.2.2.2.2.1

theorem Successful.act {target : K → Goal} {a : Tape K}
    (h : B.Successful F U target t a i j r) :
    (B.request i).order.run p.L a=some r := h.2.2.2.2.2.2

theorem paid (e : Twin (G.poll q.1 t) B)
    (f : (G.build q.1 t).request=B.request) :
    G.focus q t j=some (i,r) ↔
      B.Successful G.times G.table G.target t (G.fresh q) i j r := by
  rw [G.payment]
  have ll : ((G.build q.1 t).page G.times G.table).legal t i ↔
      ((G.poll q.1 t).page G.times G.table).legal t i := Iff.rfl
  have v : ((G.poll q.1 t).request i).valid ↔
      (B.request i).valid ∧ (B.page G.times G.table).legal t i ∧
        Register.Immutable G.target (B.request i).order := by
    change ((_ ∧ _) ↔ _)
    rw [ll,e.legal,f]
  constructor
  · rintro ⟨⟨⟨p,g,t⟩,l⟩,m,n⟩
    obtain ⟨a,b,c⟩ := v.mp g
    rw [e.offer] at n
    exact ⟨by rwa [←e.notices],a,b,c,(e.position _).symm.trans l,
      (e.wins p t).mp m,n⟩
  rintro ⟨p,u,g,t₁,l,m,n⟩
  have a := e.timely.mpr m.toTimely
  have b : ((G.poll q.1 t).notice i).present := by rwa [e.notices]
  exact ⟨⟨⟨b,v.mpr ⟨u,g,t₁⟩,a⟩,(e.position _).trans l⟩,
    (e.wins b a).mpr m,by rwa [e.offer]⟩

end
end GSH.Mixed.Hot.Booklet

