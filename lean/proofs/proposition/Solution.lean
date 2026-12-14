import Target

def f298_go (G : CensusGroup) (x : Fin G.order) (p : Fin G.order → Bool) :
    ℕ → ℕ → Fin G.order → ℕ
  | 0, _, _ => 0
  | fuel + 1, k, cur =>
      if p (G.advance cur x) then k + 1 else f298_go G x p fuel (k + 1) (G.advance cur x)

def f298_ordP (G : CensusGroup) (p : Fin G.order → Bool) (x : Fin G.order) : ℕ :=
  f298_go G x p G.order 0 G.identity

def f298_OK (G : CensusGroup) (p : Fin G.order → Bool) : Bool :=
  decide (∀ x : Fin G.order, 0 < f298_ordP G p x ∧ p (G.power x (f298_ordP G p x)) = true ∧
    ∀ k < f298_ordP G p x, 0 < k → p (G.power x k) = false)

theorem f298_om (G : CensusGroup) (p : Fin G.order → Bool) (S : Set (Fin G.order))
    (hS : ∀ y, y ∈ S ↔ p y = true) (h : f298_OK G p = true) (x : Fin G.order) :
    G.orderModulo x S = f298_ordP G p x := by
  obtain ⟨h0, h1, h2⟩ := (of_decide_eq_true h) x
  unfold CensusGroup.orderModulo
  apply le_antisymm
  · exact Nat.sInf_le ⟨h0, (hS _).2 h1⟩
  · refine le_csInf ⟨f298_ordP G p x, h0, (hS _).2 h1⟩ ?_
    rintro k ⟨hk0, hk⟩
    by_contra hlt
    have h3 := h2 k (not_le.1 hlt) hk0
    rw [(hS _).1 hk] at h3
    exact Bool.noConfusion h3

def f298_ok (G : CensusGroup) : Bool := f298_OK G (fun y => decide (y = G.identity))

def f298_ab (G : CensusGroup) : Bool :=
  decide (∀ a b : Fin G.order, G.advance a b = G.advance b a)

def f298_oc (G : CensusGroup) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin G.order =>
    f298_ordP G (fun y => decide (y = G.identity)) x = k).card

def f298_key (G : CensusGroup) : ℕ × Bool × List ℕ :=
  (G.order, f298_ab G, (List.range 23).map (f298_oc G))

theorem f298_oc_eq (G : CensusGroup) (h : f298_ok G = true) (k : ℕ) :
    G.orderCounts k = f298_oc G k := by
  unfold CensusGroup.orderCounts f298_oc
  have e : {x | G.orderModulo x {G.identity} = k} =
      ↑(Finset.univ.filter fun x : Fin G.order =>
        f298_ordP G (fun y => decide (y = G.identity)) x = k) := by
    ext x
    simp [f298_om G _ {G.identity} (fun y => by simp) h x]
  rw [e, Set.ncard_coe_finset]

theorem f298_ab_iff (G : CensusGroup) : f298_ab G = true ↔ G.IsAbelian := by
  simp [f298_ab, CensusGroup.IsAbelian]

theorem f298_key_eq (G H : CensusGroup) (hG : f298_ok G = true) (hH : f298_ok H = true)
    (hord : G.order = H.order) (hs : G.EqualSignatures H) : f298_key G = f298_key H := by
  have hab : f298_ab G = f298_ab H :=
    Bool.eq_iff_iff.2 (by rw [f298_ab_iff, f298_ab_iff]; exact hs.1)
  have hoc : f298_oc G = f298_oc H := funext fun k => by
    rw [← f298_oc_eq G hG, ← f298_oc_eq H hH]; exact congrFun hs.2.2.1 k
  exact Prod.ext hord (Prod.ext hab (by simp only [f298_key, hoc]))

def f298_inv (G : CensusGroup) (a : Fin G.order) : Fin G.order :=
  ((List.finRange G.order).find? fun b => decide (G.advance a b = G.identity)).getD G.identity

def f298_comm (G : CensusGroup) (a b : Fin G.order) : Fin G.order :=
  G.advance (G.advance (G.advance a b) (f298_inv G a)) (f298_inv G b)

def f298_derOK (G : CensusGroup) (D : Finset (Fin G.order)) : Bool :=
  decide ((∀ a a', G.advance a a' = G.identity → a' = f298_inv G a) ∧
    (∀ a, G.advance a (f298_inv G a) = G.identity ∧ G.advance (f298_inv G a) a = G.identity) ∧
    G.identity ∈ D ∧ (∀ a ∈ D, ∀ b ∈ D, G.advance a b ∈ D) ∧ (∀ a ∈ D, f298_inv G a ∈ D) ∧
    (∀ a b, f298_comm G a b ∈ D) ∧ (∀ x ∈ D, x = G.identity ∨ ∃ a b, f298_comm G a b = x))

theorem f298_derived (G : CensusGroup) (D : Finset (Fin G.order)) (h : f298_derOK G D = true) :
    G.derived = ↑D := by
  obtain ⟨hinv, hinv2, hid, hmul, hinvD, hcomm, hgen⟩ := of_decide_eq_true h
  have hcomm' : ∀ x, G.Commutator x → x ∈ D := by
    rintro x ⟨a, b, a', b', ⟨ha, -⟩, ⟨hb, -⟩, rfl⟩
    rw [hinv a a' ha, hinv b b' hb]
    exact hcomm a b
  ext x
  constructor
  · intro hx
    exact Set.mem_sInter.1 hx (↑D) ⟨⟨hid, fun a ha b hb => hmul a ha b hb,
      fun a ha b hab => by rw [hinv a b hab.1]; exact hinvD a ha⟩, fun y hy => hcomm' y hy⟩
  · intro hx
    refine Set.mem_sInter.2 ?_
    rintro S ⟨hS, hc⟩
    rcases hgen x hx with rfl | ⟨a, b, rfl⟩
    · exact hS.1
    · exact hc ⟨a, b, f298_inv G a, f298_inv G b, hinv2 a, hinv2 b, rfl⟩

def f298_img (G : CensusGroup) (D : Finset (Fin G.order)) (x : Fin G.order) :
    Finset (Fin G.order) :=
  D.image (G.advance x)

def f298_qoc (G : CensusGroup) (D : Finset (Fin G.order)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin G.order =>
    (∀ b, b < a → f298_img G D b ≠ f298_img G D a) ∧
      f298_ordP G (fun y => decide (y ∈ D)) a = k).card

theorem f298_qoc_eq (G : CensusGroup) (D : Finset (Fin G.order)) (h1 : f298_derOK G D = true)
    (h2 : f298_OK G (fun y => decide (y ∈ D)) = true) (k : ℕ) :
    G.quotientOrderCounts k = f298_qoc G D k := by
  have hd := f298_derived G D h1
  have hc : ∀ x, G.coset x = ↑(f298_img G D x) := by
    intro x
    ext a
    simp [CensusGroup.coset, hd, f298_img]
  unfold CensusGroup.quotientOrderCounts f298_qoc
  have e : {x ∈ G.cosetLeaders | G.orderModulo x G.derived = k} =
      ↑(Finset.univ.filter fun a : Fin G.order =>
        (∀ b, b < a → f298_img G D b ≠ f298_img G D a) ∧
          f298_ordP G (fun y => decide (y ∈ D)) a = k) := by
    ext a
    simp [CensusGroup.cosetLeaders, hc, hd, f298_om G _ (↑D) (fun y => by simp) h2 a]
  rw [e, Set.ncard_coe_finset]

def f298_fs (G : CensusGroup) (l : List ℕ) : Finset (Fin G.order) :=
  Finset.univ.filter fun x => x.val ∈ l

theorem f298_q37 : censusRow37.group.quotientOrderCounts 4 = 4 := by
  rw [f298_qoc_eq _ (f298_fs _ [0, 8]) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem f298_q39 : censusRow39.group.quotientOrderCounts 4 = 0 := by
  rw [f298_qoc_eq _ (f298_fs _ [0, 8]) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem f298_q40 : censusRow40.group.quotientOrderCounts 4 = 0 := by
  rw [f298_qoc_eq _ (f298_fs _ [0, 4]) (by decide +kernel) (by decide +kernel)]
  decide +kernel

theorem f298_q41 : censusRow41.group.quotientOrderCounts 4 = 4 := by
  rw [f298_qoc_eq _ (f298_fs _ [0, 12]) (by decide +kernel) (by decide +kernel)]
  decide +kernel


theorem f298_cc1 :
    (f298_ok censusRow1.group = true) ∧
    (f298_ok censusRow2.group = true) ∧
    (f298_ok censusRow3.group = true) ∧
    (f298_ok censusRow4.group = true) ∧
    (f298_ok censusRow5.group = true) ∧
    (f298_ok censusRow6.group = true) ∧
    (f298_ok censusRow7.group = true) ∧
    (f298_ok censusRow8.group = true) := by
  decide +kernel

theorem f298_c1 : f298_ok censusRow1.group = true := f298_cc1.1

theorem f298_c2 : f298_ok censusRow2.group = true := f298_cc1.2.1

theorem f298_c3 : f298_ok censusRow3.group = true := f298_cc1.2.2.1

theorem f298_c4 : f298_ok censusRow4.group = true := f298_cc1.2.2.2.1

theorem f298_c5 : f298_ok censusRow5.group = true := f298_cc1.2.2.2.2.1

theorem f298_c6 : f298_ok censusRow6.group = true := f298_cc1.2.2.2.2.2.1

theorem f298_c7 : f298_ok censusRow7.group = true := f298_cc1.2.2.2.2.2.2.1

theorem f298_c8 : f298_ok censusRow8.group = true := f298_cc1.2.2.2.2.2.2.2

theorem f298_cc2 :
    (f298_ok censusRow9.group = true) ∧
    (f298_ok censusRow10.group = true) ∧
    (f298_ok censusRow11.group = true) ∧
    (f298_ok censusRow12.group = true) ∧
    (f298_ok censusRow13.group = true) ∧
    (f298_ok censusRow14.group = true) ∧
    (f298_ok censusRow15.group = true) ∧
    (f298_ok censusRow16.group = true) := by
  decide +kernel

theorem f298_c9 : f298_ok censusRow9.group = true := f298_cc2.1

theorem f298_c10 : f298_ok censusRow10.group = true := f298_cc2.2.1

theorem f298_c11 : f298_ok censusRow11.group = true := f298_cc2.2.2.1

theorem f298_c12 : f298_ok censusRow12.group = true := f298_cc2.2.2.2.1

theorem f298_c13 : f298_ok censusRow13.group = true := f298_cc2.2.2.2.2.1

theorem f298_c14 : f298_ok censusRow14.group = true := f298_cc2.2.2.2.2.2.1

theorem f298_c15 : f298_ok censusRow15.group = true := f298_cc2.2.2.2.2.2.2.1

theorem f298_c16 : f298_ok censusRow16.group = true := f298_cc2.2.2.2.2.2.2.2

theorem f298_cc3 :
    (f298_ok censusRow17.group = true) ∧
    (f298_ok censusRow18.group = true) ∧
    (f298_ok censusRow19.group = true) ∧
    (f298_ok censusRow20.group = true) ∧
    (f298_ok censusRow21.group = true) ∧
    (f298_ok censusRow22.group = true) ∧
    (f298_ok censusRow23.group = true) ∧
    (f298_ok censusRow24.group = true) := by
  decide +kernel

theorem f298_c17 : f298_ok censusRow17.group = true := f298_cc3.1

theorem f298_c18 : f298_ok censusRow18.group = true := f298_cc3.2.1

theorem f298_c19 : f298_ok censusRow19.group = true := f298_cc3.2.2.1

theorem f298_c20 : f298_ok censusRow20.group = true := f298_cc3.2.2.2.1

theorem f298_c21 : f298_ok censusRow21.group = true := f298_cc3.2.2.2.2.1

theorem f298_c22 : f298_ok censusRow22.group = true := f298_cc3.2.2.2.2.2.1

theorem f298_c23 : f298_ok censusRow23.group = true := f298_cc3.2.2.2.2.2.2.1

theorem f298_c24 : f298_ok censusRow24.group = true := f298_cc3.2.2.2.2.2.2.2

theorem f298_cc4 :
    (f298_ok censusRow25.group = true) ∧
    (f298_ok censusRow26.group = true) ∧
    (f298_ok censusRow27.group = true) ∧
    (f298_ok censusRow28.group = true) ∧
    (f298_ok censusRow29.group = true) ∧
    (f298_ok censusRow30.group = true) ∧
    (f298_ok censusRow31.group = true) ∧
    (f298_ok censusRow32.group = true) := by
  decide +kernel

theorem f298_c25 : f298_ok censusRow25.group = true := f298_cc4.1

theorem f298_c26 : f298_ok censusRow26.group = true := f298_cc4.2.1

theorem f298_c27 : f298_ok censusRow27.group = true := f298_cc4.2.2.1

theorem f298_c28 : f298_ok censusRow28.group = true := f298_cc4.2.2.2.1

theorem f298_c29 : f298_ok censusRow29.group = true := f298_cc4.2.2.2.2.1

theorem f298_c30 : f298_ok censusRow30.group = true := f298_cc4.2.2.2.2.2.1

theorem f298_c31 : f298_ok censusRow31.group = true := f298_cc4.2.2.2.2.2.2.1

theorem f298_c32 : f298_ok censusRow32.group = true := f298_cc4.2.2.2.2.2.2.2

theorem f298_cc5 :
    (f298_ok censusRow33.group = true) ∧
    (f298_ok censusRow34.group = true) ∧
    (f298_ok censusRow35.group = true) ∧
    (f298_ok censusRow36.group = true) ∧
    (f298_ok censusRow37.group = true) ∧
    (f298_ok censusRow38.group = true) ∧
    (f298_ok censusRow39.group = true) ∧
    (f298_ok censusRow40.group = true) := by
  decide +kernel

theorem f298_c33 : f298_ok censusRow33.group = true := f298_cc5.1

theorem f298_c34 : f298_ok censusRow34.group = true := f298_cc5.2.1

theorem f298_c35 : f298_ok censusRow35.group = true := f298_cc5.2.2.1

theorem f298_c36 : f298_ok censusRow36.group = true := f298_cc5.2.2.2.1

theorem f298_c37 : f298_ok censusRow37.group = true := f298_cc5.2.2.2.2.1

theorem f298_c38 : f298_ok censusRow38.group = true := f298_cc5.2.2.2.2.2.1

theorem f298_c39 : f298_ok censusRow39.group = true := f298_cc5.2.2.2.2.2.2.1

theorem f298_c40 : f298_ok censusRow40.group = true := f298_cc5.2.2.2.2.2.2.2

theorem f298_cc6 :
    (f298_ok censusRow41.group = true) ∧
    (f298_ok censusRow42.group = true) ∧
    (f298_ok censusRow43.group = true) ∧
    (f298_ok censusRow44.group = true) ∧
    (f298_ok censusRow45.group = true) ∧
    (f298_ok censusRow46.group = true) ∧
    (f298_ok censusRow47.group = true) ∧
    (f298_ok censusRow48.group = true) := by
  decide +kernel

theorem f298_c41 : f298_ok censusRow41.group = true := f298_cc6.1

theorem f298_c42 : f298_ok censusRow42.group = true := f298_cc6.2.1

theorem f298_c43 : f298_ok censusRow43.group = true := f298_cc6.2.2.1

theorem f298_c44 : f298_ok censusRow44.group = true := f298_cc6.2.2.2.1

theorem f298_c45 : f298_ok censusRow45.group = true := f298_cc6.2.2.2.2.1

theorem f298_c46 : f298_ok censusRow46.group = true := f298_cc6.2.2.2.2.2.1

theorem f298_c47 : f298_ok censusRow47.group = true := f298_cc6.2.2.2.2.2.2.1

theorem f298_c48 : f298_ok censusRow48.group = true := f298_cc6.2.2.2.2.2.2.2

theorem f298_cc7 :
    (f298_ok censusRow49.group = true) ∧
    (f298_ok censusRow50.group = true) ∧
    (f298_ok censusRow51.group = true) ∧
    (f298_ok censusRow52.group = true) ∧
    (f298_ok censusRow53.group = true) ∧
    (f298_ok censusRow54.group = true) ∧
    (f298_ok censusRow55.group = true) ∧
    (f298_ok censusRow56.group = true) := by
  decide +kernel

theorem f298_c49 : f298_ok censusRow49.group = true := f298_cc7.1

theorem f298_c50 : f298_ok censusRow50.group = true := f298_cc7.2.1

theorem f298_c51 : f298_ok censusRow51.group = true := f298_cc7.2.2.1

theorem f298_c52 : f298_ok censusRow52.group = true := f298_cc7.2.2.2.1

theorem f298_c53 : f298_ok censusRow53.group = true := f298_cc7.2.2.2.2.1

theorem f298_c54 : f298_ok censusRow54.group = true := f298_cc7.2.2.2.2.2.1

theorem f298_c55 : f298_ok censusRow55.group = true := f298_cc7.2.2.2.2.2.2.1

theorem f298_c56 : f298_ok censusRow56.group = true := f298_cc7.2.2.2.2.2.2.2

theorem f298_cc8 :
    (f298_ok censusRow57.group = true) := by
  decide +kernel

theorem f298_c57 : f298_ok censusRow57.group = true := f298_cc8

theorem f298_kk1 :
    (f298_key censusRow1.group = (2, true, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow2.group = (3, true, [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow3.group = (4, true, [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow4.group = (4, true, [0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow5.group = (5, true, [0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow6.group = (6, true, [0, 1, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow7.group = (6, false, [0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow8.group = (7, true, [0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) := by
  decide +kernel

theorem f298_k1 : f298_key censusRow1.group = (2, true, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.1

theorem f298_k2 : f298_key censusRow2.group = (3, true, [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.2.1

theorem f298_k3 : f298_key censusRow3.group = (4, true, [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.2.2.1

theorem f298_k4 : f298_key censusRow4.group = (4, true, [0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.2.2.2.1

theorem f298_k5 : f298_key censusRow5.group = (5, true, [0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.2.2.2.2.1

theorem f298_k6 : f298_key censusRow6.group = (6, true, [0, 1, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.2.2.2.2.2.1

theorem f298_k7 : f298_key censusRow7.group = (6, false, [0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.2.2.2.2.2.2.1

theorem f298_k8 : f298_key censusRow8.group = (7, true, [0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk1.2.2.2.2.2.2.2

theorem f298_kk2 :
    (f298_key censusRow9.group = (8, true, [0, 1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow10.group = (8, true, [0, 1, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow11.group = (8, true, [0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow12.group = (8, false, [0, 1, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow13.group = (8, false, [0, 1, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow14.group = (9, true, [0, 1, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow15.group = (9, true, [0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow16.group = (10, true, [0, 1, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) := by
  decide +kernel

theorem f298_k9 : f298_key censusRow9.group = (8, true, [0, 1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.1

theorem f298_k10 : f298_key censusRow10.group = (8, true, [0, 1, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.2.1

theorem f298_k11 : f298_key censusRow11.group = (8, true, [0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.2.2.1

theorem f298_k12 : f298_key censusRow12.group = (8, false, [0, 1, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.2.2.2.1

theorem f298_k13 : f298_key censusRow13.group = (8, false, [0, 1, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.2.2.2.2.1

theorem f298_k14 : f298_key censusRow14.group = (9, true, [0, 1, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.2.2.2.2.2.1

theorem f298_k15 : f298_key censusRow15.group = (9, true, [0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.2.2.2.2.2.2.1

theorem f298_k16 : f298_key censusRow16.group = (10, true, [0, 1, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk2.2.2.2.2.2.2.2

theorem f298_kk3 :
    (f298_key censusRow17.group = (10, false, [0, 1, 5, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow18.group = (11, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow19.group = (12, true, [0, 1, 1, 2, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow20.group = (12, true, [0, 1, 3, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow21.group = (12, false, [0, 1, 7, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow22.group = (12, false, [0, 1, 1, 2, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow23.group = (12, false, [0, 1, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow24.group = (13, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0])) := by
  decide +kernel

theorem f298_k17 : f298_key censusRow17.group = (10, false, [0, 1, 5, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.1

theorem f298_k18 : f298_key censusRow18.group = (11, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.2.1

theorem f298_k19 : f298_key censusRow19.group = (12, true, [0, 1, 1, 2, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.2.2.1

theorem f298_k20 : f298_key censusRow20.group = (12, true, [0, 1, 3, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.2.2.2.1

theorem f298_k21 : f298_key censusRow21.group = (12, false, [0, 1, 7, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.2.2.2.2.1

theorem f298_k22 : f298_key censusRow22.group = (12, false, [0, 1, 1, 2, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.2.2.2.2.2.1

theorem f298_k23 : f298_key censusRow23.group = (12, false, [0, 1, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.2.2.2.2.2.2.1

theorem f298_k24 : f298_key censusRow24.group = (13, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk3.2.2.2.2.2.2.2

theorem f298_kk4 :
    (f298_key censusRow25.group = (14, true, [0, 1, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow26.group = (14, false, [0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow27.group = (15, true, [0, 1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow28.group = (16, true, [0, 1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow29.group = (16, true, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow30.group = (16, true, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow31.group = (16, true, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow32.group = (16, true, [0, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) := by
  decide +kernel

theorem f298_k25 : f298_key censusRow25.group = (14, true, [0, 1, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk4.1

theorem f298_k26 : f298_key censusRow26.group = (14, false, [0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk4.2.1

theorem f298_k27 : f298_key censusRow27.group = (15, true, [0, 1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]) := f298_kk4.2.2.1

theorem f298_k28 : f298_key censusRow28.group = (16, true, [0, 1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]) := f298_kk4.2.2.2.1

theorem f298_k29 : f298_key censusRow29.group = (16, true, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk4.2.2.2.2.1

theorem f298_k30 : f298_key censusRow30.group = (16, true, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk4.2.2.2.2.2.1

theorem f298_k31 : f298_key censusRow31.group = (16, true, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk4.2.2.2.2.2.2.1

theorem f298_k32 : f298_key censusRow32.group = (16, true, [0, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk4.2.2.2.2.2.2.2

theorem f298_kk5 :
    (f298_key censusRow33.group = (16, false, [0, 1, 9, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow34.group = (16, false, [0, 1, 1, 0, 10, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow35.group = (16, false, [0, 1, 5, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow36.group = (16, false, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow37.group = (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow38.group = (16, false, [0, 1, 11, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow39.group = (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow40.group = (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) := by
  decide +kernel

theorem f298_k33 : f298_key censusRow33.group = (16, false, [0, 1, 9, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.1

theorem f298_k34 : f298_key censusRow34.group = (16, false, [0, 1, 1, 0, 10, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.2.1

theorem f298_k35 : f298_key censusRow35.group = (16, false, [0, 1, 5, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.2.2.1

theorem f298_k36 : f298_key censusRow36.group = (16, false, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.2.2.2.1

theorem f298_k37 : f298_key censusRow37.group = (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.2.2.2.2.1

theorem f298_k38 : f298_key censusRow38.group = (16, false, [0, 1, 11, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.2.2.2.2.2.1

theorem f298_k39 : f298_key censusRow39.group = (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.2.2.2.2.2.2.1

theorem f298_k40 : f298_key censusRow40.group = (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk5.2.2.2.2.2.2.2

theorem f298_kk6 :
    (f298_key censusRow41.group = (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow42.group = (17, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow43.group = (18, true, [0, 1, 1, 2, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0])) ∧
    (f298_key censusRow44.group = (18, true, [0, 1, 1, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow45.group = (18, false, [0, 1, 9, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow46.group = (18, false, [0, 1, 3, 8, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow47.group = (18, false, [0, 1, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow48.group = (19, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0])) := by
  decide +kernel

theorem f298_k41 : f298_key censusRow41.group = (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk6.1

theorem f298_k42 : f298_key censusRow42.group = (17, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]) := f298_kk6.2.1

theorem f298_k43 : f298_key censusRow43.group = (18, true, [0, 1, 1, 2, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]) := f298_kk6.2.2.1

theorem f298_k44 : f298_key censusRow44.group = (18, true, [0, 1, 1, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk6.2.2.2.1

theorem f298_k45 : f298_key censusRow45.group = (18, false, [0, 1, 9, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk6.2.2.2.2.1

theorem f298_k46 : f298_key censusRow46.group = (18, false, [0, 1, 3, 8, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk6.2.2.2.2.2.1

theorem f298_k47 : f298_key censusRow47.group = (18, false, [0, 1, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk6.2.2.2.2.2.2.1

theorem f298_k48 : f298_key censusRow48.group = (19, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0]) := f298_kk6.2.2.2.2.2.2.2

theorem f298_kk7 :
    (f298_key censusRow49.group = (20, true, [0, 1, 1, 0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0])) ∧
    (f298_key censusRow50.group = (20, true, [0, 1, 3, 0, 0, 4, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow51.group = (20, false, [0, 1, 11, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow52.group = (20, false, [0, 1, 1, 0, 10, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow53.group = (20, false, [0, 1, 5, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow54.group = (21, true, [0, 1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0])) ∧
    (f298_key censusRow55.group = (21, false, [0, 1, 0, 14, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) ∧
    (f298_key censusRow56.group = (22, true, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10])) := by
  decide +kernel

theorem f298_k49 : f298_key censusRow49.group = (20, true, [0, 1, 1, 0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0]) := f298_kk7.1

theorem f298_k50 : f298_key censusRow50.group = (20, true, [0, 1, 3, 0, 0, 4, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk7.2.1

theorem f298_k51 : f298_key censusRow51.group = (20, false, [0, 1, 11, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk7.2.2.1

theorem f298_k52 : f298_key censusRow52.group = (20, false, [0, 1, 1, 0, 10, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk7.2.2.2.1

theorem f298_k53 : f298_key censusRow53.group = (20, false, [0, 1, 5, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk7.2.2.2.2.1

theorem f298_k54 : f298_key censusRow54.group = (21, true, [0, 1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0]) := f298_kk7.2.2.2.2.2.1

theorem f298_k55 : f298_key censusRow55.group = (21, false, [0, 1, 0, 14, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk7.2.2.2.2.2.2.1

theorem f298_k56 : f298_key censusRow56.group = (22, true, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]) := f298_kk7.2.2.2.2.2.2.2

theorem f298_kk8 :
    (f298_key censusRow57.group = (22, false, [0, 1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])) := by
  decide +kernel

theorem f298_k57 : f298_key censusRow57.group = (22, false, [0, 1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) := f298_kk8


















































































































def f298_T : List (ℕ × Bool × List ℕ) := [
  (2, true, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (3, true, [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4, true, [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (4, true, [0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (5, true, [0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (6, true, [0, 1, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (6, false, [0, 1, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (7, true, [0, 1, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8, true, [0, 1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8, true, [0, 1, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8, true, [0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8, false, [0, 1, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (8, false, [0, 1, 1, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (9, true, [0, 1, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (9, true, [0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10, true, [0, 1, 1, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (10, false, [0, 1, 5, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (11, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (12, true, [0, 1, 1, 2, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (12, true, [0, 1, 3, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (12, false, [0, 1, 7, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (12, false, [0, 1, 1, 2, 6, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (12, false, [0, 1, 3, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (13, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14, true, [0, 1, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0]),
  (14, false, [0, 1, 7, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (15, true, [0, 1, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, true, [0, 1, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 9, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 1, 0, 10, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 5, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 3, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 11, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 3, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (16, false, [0, 1, 7, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (17, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]),
  (18, true, [0, 1, 1, 2, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0]),
  (18, true, [0, 1, 1, 8, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, false, [0, 1, 9, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, false, [0, 1, 3, 8, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, false, [0, 1, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (19, true, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0]),
  (20, true, [0, 1, 1, 0, 2, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0]),
  (20, true, [0, 1, 3, 0, 0, 4, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, false, [0, 1, 11, 0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, false, [0, 1, 1, 0, 10, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (20, false, [0, 1, 5, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (21, true, [0, 1, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0]),
  (21, false, [0, 1, 0, 14, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
  (22, true, [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10]),
  (22, false, [0, 1, 11, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

theorem f298_all : fixedCensus.all (fun r => f298_ok r.group) = true := by
  simp only [fixedCensus, List.all_cons, List.all_nil, f298_c1, f298_c2, f298_c3, f298_c4, f298_c5, f298_c6, f298_c7, f298_c8, f298_c9, f298_c10, f298_c11, f298_c12, f298_c13, f298_c14, f298_c15, f298_c16, f298_c17, f298_c18, f298_c19, f298_c20, f298_c21, f298_c22, f298_c23, f298_c24, f298_c25, f298_c26, f298_c27, f298_c28, f298_c29, f298_c30, f298_c31, f298_c32, f298_c33, f298_c34, f298_c35, f298_c36, f298_c37, f298_c38, f298_c39, f298_c40, f298_c41, f298_c42, f298_c43, f298_c44, f298_c45, f298_c46, f298_c47, f298_c48, f298_c49, f298_c50, f298_c51, f298_c52, f298_c53, f298_c54, f298_c55, f298_c56, f298_c57, Bool.and_self]

theorem f298_map : fixedCensus.map (fun r => f298_key r.group) = f298_T := by
  simp only [fixedCensus, List.map_cons, List.map_nil, f298_k1, f298_k2, f298_k3, f298_k4, f298_k5, f298_k6, f298_k7, f298_k8, f298_k9, f298_k10, f298_k11, f298_k12, f298_k13, f298_k14, f298_k15, f298_k16, f298_k17, f298_k18, f298_k19, f298_k20, f298_k21, f298_k22, f298_k23, f298_k24, f298_k25, f298_k26, f298_k27, f298_k28, f298_k29, f298_k30, f298_k31, f298_k32, f298_k33, f298_k34, f298_k35, f298_k36, f298_k37, f298_k38, f298_k39, f298_k40, f298_k41, f298_k42, f298_k43, f298_k44, f298_k45, f298_k46, f298_k47, f298_k48, f298_k49, f298_k50, f298_k51, f298_k52, f298_k53, f298_k54, f298_k55, f298_k56, f298_k57]
  rfl

theorem f298_inj : ∀ i j : Fin fixedCensus.length, f298_T[i.1]? = f298_T[j.1]? →
    i = j ∨ (i.1 = 36 ∧ j.1 = 38) ∨ (i.1 = 38 ∧ j.1 = 36) ∨ (i.1 = 39 ∧ j.1 = 40) ∨
      (i.1 = 40 ∧ j.1 = 39) := by
  decide +kernel

theorem f298_getT (i : Fin fixedCensus.length) :
    f298_T[i.1]? = some (f298_key (fixedCensus.get i).group) := by
  rw [← f298_map]
  simp

theorem wishpool_solution : wishpool_target_prop := by
  intro i j
  dsimp only
  intro hord hsig
  have hG : ∀ k : Fin fixedCensus.length, f298_ok (fixedCensus.get k).group = true :=
    fun k => (List.all_eq_true.1 f298_all) _ (List.get_mem fixedCensus k)
  have hk := f298_key_eq _ _ (hG i) (hG j) hord hsig
  have hq := congrFun hsig.2.2.2.2.2 4
  rcases f298_inj i j (by rw [f298_getT, f298_getT, hk]) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · obtain rfl : i = ⟨36, by decide⟩ := Fin.ext h1
    obtain rfl : j = ⟨38, by decide⟩ := Fin.ext h2
    have hq' : censusRow37.group.quotientOrderCounts 4 =
        censusRow39.group.quotientOrderCounts 4 := hq
    rw [f298_q37, f298_q39] at hq'
    exact absurd hq' (by decide)
  · obtain rfl : i = ⟨38, by decide⟩ := Fin.ext h1
    obtain rfl : j = ⟨36, by decide⟩ := Fin.ext h2
    have hq' : censusRow39.group.quotientOrderCounts 4 =
        censusRow37.group.quotientOrderCounts 4 := hq
    rw [f298_q37, f298_q39] at hq'
    exact absurd hq' (by decide)
  · obtain rfl : i = ⟨39, by decide⟩ := Fin.ext h1
    obtain rfl : j = ⟨40, by decide⟩ := Fin.ext h2
    have hq' : censusRow40.group.quotientOrderCounts 4 =
        censusRow41.group.quotientOrderCounts 4 := hq
    rw [f298_q40, f298_q41] at hq'
    exact absurd hq' (by decide)
  · obtain rfl : i = ⟨40, by decide⟩ := Fin.ext h1
    obtain rfl : j = ⟨39, by decide⟩ := Fin.ext h2
    have hq' : censusRow41.group.quotientOrderCounts 4 =
        censusRow40.group.quotientOrderCounts 4 := hq
    rw [f298_q40, f298_q41] at hq'
    exact absurd hq' (by decide)
