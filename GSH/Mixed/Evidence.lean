module

public import GSH.Mixed.CutRead

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Mixed.PacketSpec
variable {T : Action α M V} {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D} {q i j k r m n δ : Nat}
    {t u : Tape α M D g.d} {w v : Journal α M D g.d}
    {p : Param} {P Q : Line} {a : Rank p}
    {good : Tape α M D d → Prop} {Y : Tape α M D d → Line}

open Journal

def Evidence (F : Almanac T R s C L D) (w : Journal α M D g.d) (h : Recent p)
    (a b c y : Tape α M D g.d) :=
  Canonical a ∧ Canonical b ∧ Canonical c ∧ WellFormed L (erase (attach w (a++b++c++y))) ∧
  RankTrace (F.line (erase (attach w (a++b++c++y)))) s.δ h
    (headAt w) (headAt w+headAt a) (headAt w+headAt (a++b)) (headAt w+headAt (a++b++c))

namespace Evidence
variable {h : Recent p}

theorem regular (F : Almanac T R s C L D) (w : Journal α M D g.d) (h : Recent p) :
    Quad (Evidence F w h) := by
  have first := (F.cold.intro_arc s.δ h).grown w |>.interior
  have second := (F.cold.restart_arc s.δ h).grown w |>.head
  let runs (k : Fin p.hist) := ((F.cold.firstRun k.val).grown w).tail.two
      ((F.cold.visit (p.hist-(k.val+1))).grown w).head And
  have ok := Quad.exists (Listed.fin p.hist) runs
  apply ((marks_regular w).two (first.two (second.two ok And) And) And).congr
  intro a b c y
  simp only [Evidence,List.append_assoc]
  constructor
  · rintro ⟨⟨ca,cb,cc,i,j⟩,⟨f,u⟩,⟨_,v⟩,n,⟨_,_,_,e⟩,_,_,_,t⟩
    exact ⟨ca,cb,cc,f,i,j,by rw [←List.append_assoc,head_advance (a++b)];omega,u,v,n,e,t⟩
  rintro ⟨ca,cb,cc,f,z⟩
  obtain ⟨a₁,a₂,a₃⟩ := z.sites
  obtain ⟨i,j,_,u,v,n,e,t⟩ := z
  exact ⟨⟨ca,cb,cc,i,j⟩,⟨f,u⟩,⟨f,v⟩,n,⟨f,a₁,a₂,e⟩,f,a₂,a₃.1,t⟩

variable {a b c e f z x y : Tape α M D g.d}

private theorem recover (h : Canonical a) (k : Canonical e) 
    (eq : a++b=e++f) (q : headAt a=headAt e) : a=e := by
  have len := h.index_eq b
  rw [eq,q,k.index_eq f] at len
  have u := congrArg (List.take a.length) eq
  rw [List.take_left,←len,List.take_left] at u
  exact u

theorem unique (v : Evidence F w h a b c y) (u : Evidence F w h e f z y)
    (eq : a++b++c=e++f++z) : a=e ∧ b=f ∧ c=z := by
  obtain ⟨ha,hb,_,_,v⟩ := v
  obtain ⟨he,hf,_,_,u⟩ := u
  rw [eq] at v
  obtain ⟨eq₁,eq₂⟩ := v.unique u
  have t := recover (ha.add.mpr hb) (he.add.mpr hf) eq (Nat.add_left_cancel eq₂)
  obtain rfl := recover ha he t (Nat.add_left_cancel eq₁)
  obtain rfl := List.append_cancel_left t
  exact ⟨rfl,rfl,List.append_cancel_left eq⟩

theorem transfer (v : Evidence F w h a b c y)
    (k : CommonSite F (headAt w) (attach w (a++b++c++y)) (attach w (a++b++c++x))
      (headAt w+headAt (a++b++c))) : Evidence F w h a b c x :=
  ⟨v.1,v.2.1,v.2.2.1,k.second,v.2.2.2.2.transfer k.raw⟩

end Evidence
end
end GSH.Mixed.Cold
