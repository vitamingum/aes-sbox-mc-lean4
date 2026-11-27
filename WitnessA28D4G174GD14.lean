import AesSboxSlp

/-!
# WitnessA28D4G174GD14: Kernel-Verified Forward AES S-Box SLP (A=28, AD=4, G=174, GD=14)

New directory-wide minimum gate count (G=174 < 176) at A=28, AD=4, GD=14 across all 111 forward AES S-box
circuits in NIST usnistgov/Circuits@12030e3 (strictly dominates 5 NIST circuits including
aes-sbox-a28-ad4-g176-gd14 by -2 gates at GD=14).

Exact metrics (certified in the Lean 4 kernel with `decide +kernel`, zero `sorry`, zero `native_decide`):
- `#AND (A)`        = 28
- `AND depth (AD)`  = 4
- `#Gates (G)`      = 174 (28 AND + 101 XOR + 45 XNOR; 0 NOT gates)
- `Gate depth (GD)` = 14
- `256/256` exact agreement with FIPS-197 (`aesSboxLut` and algebraic `GF(2^8)` `aesSboxAlg`).
-/

namespace WitnessA28D4G174GD14

open AesSboxMc AesSboxSlp

def aesSbox_a28_ad4_g174_gd14 : SlpCircuit where
  gates := [
    ⟨.xor ,   1,   7⟩, -- w8: t1
    ⟨.xor ,   0,   8⟩, -- w9: t2
    ⟨.xor ,   0,   5⟩, -- w10: t3
    ⟨.xor ,   3,   7⟩, -- w11: t4
    ⟨.xnor,   1,   6⟩, -- w12: t5
    ⟨.xor ,   2,   6⟩, -- w13: t6
    ⟨.xor ,  12,  10⟩, -- w14: t7
    ⟨.xor ,  13,   4⟩, -- w15: t8
    ⟨.xor ,  13,  10⟩, -- w16: t9
    ⟨.xor ,  15,  14⟩, -- w17: t10
    ⟨.xnor,   0,   4⟩, -- w18: t11
    ⟨.xor ,   5,   8⟩, -- w19: t12
    ⟨.xor ,  16,  11⟩, -- w20: t13
    ⟨.xor ,  18,   6⟩, -- w21: t14
    ⟨.xnor,  11,   0⟩, -- w22: t15
    ⟨.xor ,  11,   2⟩, -- w23: t16
    ⟨.xor ,  19,   3⟩, -- w24: t17
    ⟨.xnor,  17,   1⟩, -- w25: t18
    ⟨.xor ,  20,  15⟩, -- w26: t19
    ⟨.xor ,  14,  11⟩, -- w27: t20
    ⟨.xor ,   1,   4⟩, -- w28: t21
    ⟨.xnor,  28,   3⟩, -- w29: t22
    ⟨.xnor,  29,   2⟩, -- w30: t23
    ⟨.xor ,  28,  10⟩, -- w31: t24
    ⟨.xor ,  30,  16⟩, -- w32: t25
    ⟨.xnor,  29,  14⟩, -- w33: t26
    ⟨.xor ,   2,   7⟩, -- w34: t27
    ⟨.xnor,  34,   0⟩, -- w35: t28
    ⟨.xor ,  34,   5⟩, -- w36: t29
    ⟨.xor ,  18,   1⟩, -- w37: t30
    ⟨.and ,  30,  18⟩, -- w38: a1
    ⟨.and ,  21,  22⟩, -- w39: a2
    ⟨.and ,  24,  23⟩, -- w40: a3
    ⟨.and ,  29,  19⟩, -- w41: a4
    ⟨.and ,  17,   9⟩, -- w42: a5
    ⟨.and ,  31,  12⟩, -- w43: a6
    ⟨.xor ,  42,  38⟩, -- w44: t31
    ⟨.xor ,  41,  43⟩, -- w45: t32
    ⟨.xor ,  44,  40⟩, -- w46: t33
    ⟨.xnor,  46,  18⟩, -- w47: t34
    ⟨.xnor,  29,  46⟩, -- w48: t35
    ⟨.xnor,  10,  21⟩, -- w49: t36
    ⟨.and ,  14,  13⟩, -- w50: a7
    ⟨.and ,  33,  35⟩, -- w51: a8
    ⟨.and ,  37,  27⟩, -- w52: a9
    ⟨.xor ,  51,  52⟩, -- w53: t37
    ⟨.xor ,  45,  10⟩, -- w54: t38
    ⟨.xor ,  40,  41⟩, -- w55: t39
    ⟨.xor ,  38,  51⟩, -- w56: t40
    ⟨.xor ,  39,  50⟩, -- w57: t41
    ⟨.xor ,  57,  53⟩, -- w58: t42
    ⟨.xor ,  58,  45⟩, -- w59: t43
    ⟨.xnor,  57,  54⟩, -- w60: t44
    ⟨.xnor,  29,  50⟩, -- w61: t45
    ⟨.xnor,  56,  55⟩, -- w62: t46
    ⟨.xnor,  62,  16⟩, -- w63: t47
    ⟨.xnor,  62,  11⟩, -- w64: t48
    ⟨.xor ,  62,  29⟩, -- w65: t49
    ⟨.xnor,  62,  49⟩, -- w66: t50
    ⟨.xor ,  53,  54⟩, -- w67: t51
    ⟨.xor ,  42,  61⟩, -- w68: t52
    ⟨.xor ,  68,  55⟩, -- w69: t53
    ⟨.xnor,  68,  56⟩, -- w70: t54
    ⟨.xor ,  70,  58⟩, -- w71: t55
    ⟨.xnor,  69,  58⟩, -- w72: t56
    ⟨.and ,  60,  70⟩, -- w73: a10
    ⟨.and ,  73,  69⟩, -- w74: a11
    ⟨.xnor,  12,  73⟩, -- w75: t57
    ⟨.xnor,  69,  73⟩, -- w76: t58
    ⟨.and ,  62,  67⟩, -- w77: a12
    ⟨.and ,  77,  69⟩, -- w78: a13
    ⟨.xor ,  73,  66⟩, -- w79: t59
    ⟨.and ,  72,  76⟩, -- w80: a14
    ⟨.xnor,  33,  78⟩, -- w81: t60
    ⟨.xor ,  81,  80⟩, -- w82: t61
    ⟨.xor ,  48,  81⟩, -- w83: t62
    ⟨.xnor,  82,   8⟩, -- w84: t63
    ⟨.xor ,  58,  77⟩, -- w85: t64
    ⟨.and ,  71,  85⟩, -- w86: a15
    ⟨.xor ,  75,  86⟩, -- w87: t65
    ⟨.xor ,   3,  77⟩, -- w88: t66
    ⟨.xor ,  64,  73⟩, -- w89: t67
    ⟨.xnor,  33,  73⟩, -- w90: t68
    ⟨.xor ,   6,  77⟩, -- w91: t69
    ⟨.xnor,  14,  77⟩, -- w92: t70
    ⟨.xnor,  12,  77⟩, -- w93: t71
    ⟨.xor ,  23,  77⟩, -- w94: t72
    ⟨.xor ,  88,  26⟩, -- w95: t73
    ⟨.xor ,  78,  90⟩, -- w96: t74
    ⟨.xor ,  74,  89⟩, -- w97: t75
    ⟨.xor ,  75,  88⟩, -- w98: t76
    ⟨.xor ,  93,  90⟩, -- w99: t77
    ⟨.xnor,  95,  86⟩, -- w100: t78
    ⟨.xor ,  96,  86⟩, -- w101: t79
    ⟨.xor ,  80,  99⟩, -- w102: t80
    ⟨.xnor,  92,  86⟩, -- w103: t81
    ⟨.xnor,  80,  98⟩, -- w104: t82
    ⟨.xor ,  91,  86⟩, -- w105: t83
    ⟨.xnor, 101,  26⟩, -- w106: t84
    ⟨.xnor, 102,  37⟩, -- w107: t85
    ⟨.xnor,  97,  86⟩, -- w108: t86
    ⟨.and , 108, 104⟩, -- w109: a16
    ⟨.xnor,  59, 103⟩, -- w110: t87
    ⟨.and ,  82, 103⟩, -- w111: a17
    ⟨.xor , 110, 109⟩, -- w112: t88
    ⟨.xnor,  20, 100⟩, -- w113: t89
    ⟨.and ,  84, 113⟩, -- w114: a18
    ⟨.xor , 101,  32⟩, -- w115: t90
    ⟨.xor ,  63,  74⟩, -- w116: t91
    ⟨.xor ,  47,  80⟩, -- w117: t92
    ⟨.xor ,  74,  79⟩, -- w118: t93
    ⟨.xor ,  10,  78⟩, -- w119: t94
    ⟨.xor ,  65,  74⟩, -- w120: t95
    ⟨.xor , 120,  80⟩, -- w121: t96
    ⟨.xor , 121,  59⟩, -- w122: t97
    ⟨.xor ,  80, 116⟩, -- w123: t98
    ⟨.xor , 123,  46⟩, -- w124: t99
    ⟨.xnor, 123,  15⟩, -- w125: t100
    ⟨.xnor, 123,   0⟩, -- w126: t101
    ⟨.xor , 123,  22⟩, -- w127: t102
    ⟨.xor ,  16,  78⟩, -- w128: t103
    ⟨.xnor, 128,  80⟩, -- w129: t104
    ⟨.xor , 128,  24⟩, -- w130: t105
    ⟨.xor ,  36,  78⟩, -- w131: t106
    ⟨.xnor, 131, 116⟩, -- w132: t107
    ⟨.xor ,  25,  78⟩, -- w133: t108
    ⟨.xor , 133,  80⟩, -- w134: t109
    ⟨.xnor, 119, 116⟩, -- w135: t110
    ⟨.xnor, 132,  48⟩, -- w136: t111
    ⟨.xor , 118,  86⟩, -- w137: t112
    ⟨.xor , 137,  21⟩, -- w138: t113
    ⟨.xnor, 130,  87⟩, -- w139: t114
    ⟨.and , 139, 125⟩, -- w140: a19
    ⟨.xor , 118,  94⟩, -- w141: t115
    ⟨.xor , 116,  99⟩, -- w142: t116
    ⟨.and , 142, 132⟩, -- w143: a20
    ⟨.and , 101, 121⟩, -- w144: a21
    ⟨.and , 106, 127⟩, -- w145: a22
    ⟨.and , 137, 102⟩, -- w146: a23
    ⟨.and , 138, 107⟩, -- w147: a24
    ⟨.and , 134, 105⟩, -- w148: a25
    ⟨.xor , 109, 146⟩, -- w149: t117
    ⟨.and , 141, 135⟩, -- w150: a26
    ⟨.and , 129, 100⟩, -- w151: a27
    ⟨.xor , 117, 144⟩, -- w152: t118
    ⟨.xor ,  81, 143⟩, -- w153: t119
    ⟨.xor , 136, 151⟩, -- w154: t120
    ⟨.xor , 150, 111⟩, -- w155: t121
    ⟨.xor , 149, 153⟩, -- w156: t122
    ⟨.xor , 144, 148⟩, -- w157: t123
    ⟨.xor , 157, 145⟩, -- w158: t124
    ⟨.xor , 122, 146⟩, -- w159: t125
    ⟨.xor , 124, 109⟩, -- w160: t126
    ⟨.and , 115, 126⟩, -- w161: a28
    ⟨.xor , 112, 155⟩, -- w162: t127
    ⟨.xor , 147, 114⟩, -- w163: t128
    ⟨.xor , 154, 114⟩, -- w164: t129
    ⟨.xor , 151,  83⟩, -- w165: t130
    ⟨.xor , 143, 111⟩, -- w166: t131
    ⟨.xor , 157, 161⟩, -- w167: t132
    ⟨.xor , 165, 166⟩, -- w168: t133
    ⟨.xor , 165, 159⟩, -- w169: t134
    ⟨.xor , 169, 158⟩, -- w170: S2
    ⟨.xor , 140, 161⟩, -- w171: t135
    ⟨.xor , 140, 155⟩, -- w172: t136
    ⟨.xor , 164, 171⟩, -- w173: S3
    ⟨.xor , 166, 160⟩, -- w174: t137
    ⟨.xnor, 162, 171⟩, -- w175: S4
    ⟨.xnor, 163, 174⟩, -- w176: S0
    ⟨.xor , 156, 158⟩, -- w177: S5
    ⟨.xnor,  87, 167⟩, -- w178: S1
    ⟨.xor , 167, 168⟩, -- w179: S6
    ⟨.xor , 149, 152⟩, -- w180: t138
    ⟨.xnor, 180, 172⟩ -- w181: S7
  ]
  outs := [176, 178, 170, 173, 175, 177, 179, 181]

theorem aesSbox_a28_ad4_g174_gd14_cert :
    IsAesSboxSlp aesSbox_a28_ad4_g174_gd14 28 4 174 14 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel,
   eval_eq_aesSboxLut_of_evalAll256 aesSbox_a28_ad4_g174_gd14 (by decide +kernel)⟩

theorem aesSbox_a28_ad4_g174_gd14_cert_alg :
    ∀ x : BitVec 8, aesSbox_a28_ad4_g174_gd14.eval x = aesSboxAlg x :=
  aesSbox_a28_ad4_g174_gd14_cert.eq_alg

#print axioms aesSbox_a28_ad4_g174_gd14_cert

end WitnessA28D4G174GD14
