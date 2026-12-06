import Pairs1
import Pairs2
import Pairs4
import Pairs6
import Pairs8
import Pairs10
import Pairs12
import Pairs14
import Pairs16
import Pairs18
import Pairs20
import Pairs22
import Pairs24
import Pairs26
import Pairs28
import Pairs30
namespace UnderwoodCertificate
def Passed (c : Case) (g : Nat) (rs : List (Nat × List Nat)) : Prop := c.g = g ∧ bezoutOK c = true ∧ factorsOK c checkedPrimes = true ∧ c.generators.all (fun (p,a) => residueCover p c.g a) = true ∧ prepared c = rs ∧ rs.all (fun p => rs.all (pairOK g p)) = true
theorem passed1 : Passed c1 1 rows1 := ⟨rfl,bezout1,factor1,cover1,coverTable1,pairs1⟩
theorem passed2 : Passed c2 2 rows2 := ⟨rfl,bezout2,factor2,cover2,coverTable2,pairs2⟩
theorem passed4 : Passed c4 4 rows4 := ⟨rfl,bezout4,factor4,cover4,coverTable4,pairs4⟩
theorem passed6 : Passed c6 6 rows6 := ⟨rfl,bezout6,factor6,cover6,coverTable6,pairs6⟩
theorem passed8 : Passed c8 8 rows8 := ⟨rfl,bezout8,factor8,cover8,coverTable8,pairs8⟩
theorem passed10 : Passed c10 10 rows10 := ⟨rfl,bezout10,factor10,cover10,coverTable10,pairs10⟩
theorem passed12 : Passed c12 12 rows12 := ⟨rfl,bezout12,factor12,cover12,coverTable12,pairs12⟩
theorem passed14 : Passed c14 14 rows14 := ⟨rfl,bezout14,factor14,cover14,coverTable14,pairs14⟩
theorem passed16 : Passed c16 16 rows16 := ⟨rfl,bezout16,factor16,cover16,coverTable16,pairs16⟩
theorem passed18 : Passed c18 18 rows18 := ⟨rfl,bezout18,factor18,cover18,coverTable18,pairs18⟩
theorem passed20 : Passed c20 20 rows20 := ⟨rfl,bezout20,factor20,cover20,coverTable20,pairs20⟩
theorem passed22 : Passed c22 22 rows22 := ⟨rfl,bezout22,factor22,cover22,coverTable22,pairs22⟩
theorem passed24 : Passed c24 24 rows24 := ⟨rfl,bezout24,factor24,cover24,coverTable24,pairs24⟩
theorem passed26 : Passed c26 26 rows26 := ⟨rfl,bezout26,factor26,cover26,coverTable26,pairs26⟩
theorem passed28 : Passed c28 28 rows28 := ⟨rfl,bezout28,factor28,cover28,coverTable28,pairs28⟩
theorem passed30 : Passed c30 30 rows30 := ⟨rfl,bezout30,factor30,cover30,coverTable30,pairs30⟩
theorem certified : primesOK certPrimes [] = true ∧ Passed c1 1 rows1 ∧ Passed c2 2 rows2 ∧ Passed c4 4 rows4 ∧ Passed c6 6 rows6 ∧ Passed c8 8 rows8 ∧ Passed c10 10 rows10 ∧ Passed c12 12 rows12 ∧ Passed c14 14 rows14 ∧ Passed c16 16 rows16 ∧ Passed c18 18 rows18 ∧ Passed c20 20 rows20 ∧ Passed c22 22 rows22 ∧ Passed c24 24 rows24 ∧ Passed c26 26 rows26 ∧ Passed c28 28 rows28 ∧ Passed c30 30 rows30 :=
  ⟨all_primes_checked,passed1,passed2,passed4,passed6,passed8,passed10,passed12,passed14,passed16,passed18,passed20,passed22,passed24,passed26,passed28,passed30⟩
end UnderwoodCertificate
#print axioms UnderwoodCertificate.certified
