module

public import GSH.Mixed.Load

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}
open Dispatching

def Reissue (F : Almanac T R s C L (Record D₀ M V b Aux)) (h : Recent p)
    (w v : Journal α M (Record D₀ M V b Aux) g.d) :=
  ∀ a b c y, Evidence F w h a b c y ↔ Evidence F v h a b c y

theorem reissue (F : Almanac T R s C L (Record D₀ M V b Aux)) (h : Recent p) :
    Recallable (Reissue F h) := by
  have a := (F.cold.intro_arc s.δ h).erase.recall
  have b := (F.cold.restart_arc s.δ h).erase.recall
  have c (k : Fin p.hist) := (F.cold.firstRun k.val).erase.recall.and
      (F.cold.visit (p.hist-(k.val+1))).erase.recall
  have d := Recallable.forAll (Listed.fin p.hist) c
  apply (a.and (b.and d)).strengthen
  intro w v e a b c y
  have ij : headAt a≤headAt (a++b) := by rw [head_advance];omega
  have jq : headAt (a++b)≤headAt (a++b++c) := by rw [head_advance (a++b)];omega
  have qy : headAt (a++b++c)≤headAt (a++b++c++y) := by rw [head_advance (a++b++c)];omega
  have start := e.1 (Nat.le_trans ij jq) qy
  have stop := e.2.1 jq qy
  have same (k : Fin p.hist) := and_congr
    (iff_of_eq ((e.2.2 k).1 ij (Nat.le_trans jq qy))) (iff_of_eq ((e.2.2 k).2 jq qy))
  let S (w : Journal α M (Record D₀ M V _ Aux) g.d) :=
    erase (attach w (a++b++c++y))
  let L₁ w := F.line (S w)
  have eq (w : Journal α M (Record D₀ M V _ Aux) g.d) :
      Evidence F w h a b c y ↔ Canonical a ∧ Canonical b ∧ Canonical c ∧
      0<headAt a ∧ headAt a<headAt (a++b) ∧
      (WellFormed L (S w) ∧ Intro (L₁ w) s.δ h (headAt w+headAt a)
        (headAt w+headAt (a++b++c))) ∧
      (WellFormed L (S w) ∧ Restart (L₁ w) s.δ h (headAt w+headAt (a++b))
        (headAt w+headAt (a++b++c))) ∧
      ∃ k : Fin p.hist, (WellFormed L (S w) ∧ Alive (L₁ w) (headAt w+headAt a) ∧
          Alive (L₁ w) (headAt w+headAt (a++b)) ∧
          (L₁ w).earlier (headAt w+headAt a) (headAt w+headAt (a++b))=k.val+1) ∧
        WellFormed L (S w) ∧ Alive (L₁ w) (headAt w+headAt (a++b)) ∧
          headAt w+headAt (a++b++c)<(L₁ w).bound ∧
          (L₁ w).chart.step (headAt w+headAt (a++b)) (p.hist-(k.val+1))=
            headAt w+headAt (a++b++c) := by
    constructor
    · rintro ⟨c₁,c₂,c₃,g₁,t⟩
      obtain ⟨u,v,x⟩ := t.sites
      obtain ⟨e₁,e₂,_,a₁,a₂,k,l,d⟩ := t
      exact ⟨c₁,c₂,c₃,by omega,by omega,⟨g₁,a₁⟩,⟨g₁,a₂⟩,k,⟨g₁,u,v,l⟩,g₁,v,x.1,d⟩
    rintro ⟨c₁,c₂,c₃,e₁,e₂,⟨g₁,a₁⟩,⟨_,a₂⟩,k,⟨_,_,_,l⟩,_,_,_,d⟩
    exact ⟨c₁,c₂,c₃,g₁,by omega,by omega,by omega,a₁,a₂,k,l,d⟩
  rw [eq,eq]
  apply and_congr_right
  intro _
  exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr (iff_of_eq start) (and_congr (iff_of_eq stop)
      (exists_congr fun k => same k))))))

end
end GSH.Mixed.Cold

