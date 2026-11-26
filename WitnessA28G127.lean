import AesSboxSlp

/-!
# WitnessA28G127: Kernel-Verified Forward AES S-Box SLP (A=28, AD=5, G=127, GD=23)

Forward AES S-box (A=28, AD=5, G=127, GD=23, XX=99): new nondominated Pareto trade-off point between NIST (commit 12030e3) aes-sbox-a28-ad5-g124-gd27 and aes-sbox-a28-ad5-g128-gd20.

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 28
- `AND depth (AD)`  = 5
- `#Gates (G)`      = 127 (28 AND + 62 XOR + 37 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 23
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace WitnessA28G127

open AesSboxMc AesSboxSlp

def aesSbox_a28_ad5_g127_gd23 : SlpCircuit where
  gates := [
    ⟨.xor ,   0,   2⟩, -- w8: t1
    ⟨.xor ,   8,   1⟩, -- w9: t2
    ⟨.xor ,   3,   6⟩, -- w10: t3
    ⟨.xnor,   5,   9⟩, -- w11: t4
    ⟨.xnor,   7,   8⟩, -- w12: t5
    ⟨.xor ,   3,   4⟩, -- w13: t6
    ⟨.xnor,  12,   5⟩, -- w14: t7
    ⟨.xor ,  13,   5⟩, -- w15: t8
    ⟨.xnor,   2,   3⟩, -- w16: t9
    ⟨.xnor,   3,   8⟩, -- w17: t10
    ⟨.xor ,  10,   2⟩, -- w18: t11
    ⟨.and ,  18,  15⟩, -- w19: a1
    ⟨.xnor,  11,  12⟩, -- w20: t12
    ⟨.and ,  12,  16⟩, -- w21: a2
    ⟨.and ,  14,  18⟩, -- w22: a3
    ⟨.xnor,   4,  20⟩, -- w23: t13
    ⟨.xor ,   7,  10⟩, -- w24: t14
    ⟨.xnor,  24,   5⟩, -- w25: t15
    ⟨.xnor,  10,  11⟩, -- w26: t16
    ⟨.xor ,  25,  23⟩, -- w27: t17
    ⟨.xnor,   6,  14⟩, -- w28: t18
    ⟨.xnor,  26,   4⟩, -- w29: t19
    ⟨.xnor,   8,  23⟩, -- w30: t20
    ⟨.xnor,  27,  16⟩, -- w31: t21
    ⟨.and ,  29,  17⟩, -- w32: a4
    ⟨.and ,  14,  26⟩, -- w33: a5
    ⟨.and ,  15,  26⟩, -- w34: a6
    ⟨.and ,  27,  20⟩, -- w35: a7
    ⟨.and ,  11,  31⟩, -- w36: a8
    ⟨.and ,  24,  28⟩, -- w37: a9
    ⟨.and ,  25,  30⟩, -- w38: a10
    ⟨.xor ,  32,  37⟩, -- w39: t22
    ⟨.xor ,  39,  35⟩, -- w40: t23
    ⟨.xnor,  40,  21⟩, -- w41: t24
    ⟨.xor ,  22,  39⟩, -- w42: t25
    ⟨.xor ,  22,  34⟩, -- w43: t26
    ⟨.xor ,  43,  36⟩, -- w44: t27
    ⟨.xor ,  43,  38⟩, -- w45: t28
    ⟨.xnor,  45,  37⟩, -- w46: t29
    ⟨.xor ,  44,  40⟩, -- w47: t30
    ⟨.xnor,  47,  17⟩, -- w48: t31
    ⟨.xnor,  19,  43⟩, -- w49: t32
    ⟨.xnor,  41,  48⟩, -- w50: t33
    ⟨.xor ,  19,  33⟩, -- w51: t34
    ⟨.xnor,  51,  25⟩, -- w52: t35
    ⟨.xnor,  52,  42⟩, -- w53: t36
    ⟨.and ,  41,  53⟩, -- w54: a11
    ⟨.xor ,  53,  46⟩, -- w55: t37
    ⟨.xnor,  48,  54⟩, -- w56: t38
    ⟨.xor ,  46,  54⟩, -- w57: t39
    ⟨.xor ,  57,  47⟩, -- w58: t40
    ⟨.and ,  56,  46⟩, -- w59: a12
    ⟨.and ,  57,  50⟩, -- w60: a13
    ⟨.xor ,  53,  60⟩, -- w61: t41
    ⟨.xnor,  50,  59⟩, -- w62: t42
    ⟨.xor ,  61,  28⟩, -- w63: t43
    ⟨.xnor,  28,  59⟩, -- w64: t44
    ⟨.xor ,  57,  59⟩, -- w65: t45
    ⟨.xnor,  62,  40⟩, -- w66: t46
    ⟨.xnor,  61,  10⟩, -- w67: t47
    ⟨.xor ,  61,  31⟩, -- w68: t48
    ⟨.xor ,  63,  13⟩, -- w69: t49
    ⟨.xnor,  30,  59⟩, -- w70: t50
    ⟨.xnor,  64,  29⟩, -- w71: t51
    ⟨.and ,  62,  61⟩, -- w72: a14
    ⟨.and ,  65,  55⟩, -- w73: a15
    ⟨.xor ,   0,  67⟩, -- w74: t52
    ⟨.xor ,  58,  72⟩, -- w75: t53
    ⟨.xnor,  17,  73⟩, -- w76: t54
    ⟨.xor ,  75,   0⟩, -- w77: t55
    ⟨.xnor,  76,  30⟩, -- w78: t56
    ⟨.xor ,  75,   9⟩, -- w79: t57
    ⟨.xor ,  24,  73⟩, -- w80: t58
    ⟨.xor ,  77,  13⟩, -- w81: t59
    ⟨.xnor,  59,  75⟩, -- w82: t60
    ⟨.xor ,  82,  31⟩, -- w83: t61
    ⟨.xor ,  82,  12⟩, -- w84: t62
    ⟨.xor ,  82,  11⟩, -- w85: t63
    ⟨.xor ,  82,  16⟩, -- w86: t64
    ⟨.xnor,  83,  11⟩, -- w87: t65
    ⟨.xor ,  69,  76⟩, -- w88: t66
    ⟨.xnor,  88,  81⟩, -- w89: t67
    ⟨.xor ,  88,  70⟩, -- w90: t68
    ⟨.xor ,  90,  82⟩, -- w91: t69
    ⟨.xnor,  89,  12⟩, -- w92: t70
    ⟨.xnor,  89,  31⟩, -- w93: t71
    ⟨.xor ,  23,  81⟩, -- w94: t72
    ⟨.and ,  63,  75⟩, -- w95: a16
    ⟨.and ,  64,  76⟩, -- w96: a17
    ⟨.and ,  80,  70⟩, -- w97: a18
    ⟨.xnor,  45,  96⟩, -- w98: t73
    ⟨.xnor,  52,  96⟩, -- w99: t74
    ⟨.and ,  71,  78⟩, -- w100: a19
    ⟨.and ,  79,  69⟩, -- w101: a20
    ⟨.and ,  77,  68⟩, -- w102: a21
    ⟨.xor , 100,   5⟩, -- w103: t75
    ⟨.xor ,  66,  98⟩, -- w104: t76
    ⟨.xor , 101,  49⟩, -- w105: t77
    ⟨.and ,  89,  83⟩, -- w106: a22
    ⟨.and ,  67,  94⟩, -- w107: a23
    ⟨.and ,  74,  81⟩, -- w108: a24
    ⟨.and ,  91,  84⟩, -- w109: a25
    ⟨.xor , 103, 106⟩, -- w110: t78
    ⟨.xor ,  95, 104⟩, -- w111: t79
    ⟨.xor , 106,  99⟩, -- w112: t80
    ⟨.xor , 107, 106⟩, -- w113: t81
    ⟨.xor , 103, 104⟩, -- w114: t82
    ⟨.xor , 105,  97⟩, -- w115: t83
    ⟨.xor ,  29, 107⟩, -- w116: t84
    ⟨.and ,  87,  92⟩, -- w117: a26
    ⟨.and ,  93,  86⟩, -- w118: a27
    ⟨.and ,  90,  85⟩, -- w119: a28
    ⟨.xor , 108, 111⟩, -- w120: t85
    ⟨.xor , 114, 119⟩, -- w121: t86
    ⟨.xor , 114, 118⟩, -- w122: t87
    ⟨.xor , 115, 116⟩, -- w123: t88
    ⟨.xor , 113, 120⟩, -- w124: S5
    ⟨.xor , 105, 122⟩, -- w125: S1
    ⟨.xor , 112, 118⟩, -- w126: S6
    ⟨.xor , 110, 117⟩, -- w127: t89
    ⟨.xnor, 127,  51⟩, -- w128: S2
    ⟨.xor , 102, 121⟩, -- w129: S3
    ⟨.xor , 111, 112⟩, -- w130: t90
    ⟨.xor , 127, 123⟩, -- w131: S0
    ⟨.xor , 127, 130⟩, -- w132: S7
    ⟨.xor , 109, 113⟩, -- w133: t91
    ⟨.xor , 133, 101⟩ -- w134: S4
  ]
  outs := [131, 125, 128, 129, 134, 124, 126, 132]

theorem aesSbox_a28_ad5_g127_gd23_cert :
    IsAesSboxSlp aesSbox_a28_ad5_g127_gd23 28 5 127 23 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesSboxLut_of_evalAll256 aesSbox_a28_ad5_g127_gd23 (by decide +kernel)⟩

theorem aesSbox_a28_ad5_g127_gd23_cert_alg :
    ∀ x : BitVec 8, aesSbox_a28_ad5_g127_gd23.eval x = aesSboxAlg x :=
  aesSbox_a28_ad5_g127_gd23_cert.eq_alg

#print axioms aesSbox_a28_ad5_g127_gd23_cert

end WitnessA28G127
