#!/usr/bin/env bash
# Builds native/build/libzektor_verified.{dylib,so}: the proven functions and the parts of the Lean
# runtime they use, statically linked on macOS, so a caller needs nothing else from Lean installed.
# On Linux it loads Lean's libleanshared.so, which is copied beside it.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build

prefix=$(lean --print-prefix)
ir=.lake/build/ir
obj=native/build/obj
rm -rf native/build && mkdir -p "$obj"

# LEAN_EXPORTING makes the @[export] functions visible outside the library.
for c in native/shim.c "$ir/ZektorVerified.c" "$ir/ZektorVerified/Cidr.c" "$ir/ZektorVerified/Billing.c" \
         "$ir/ZektorVerified/Storage.c" "$ir/ZektorVerified/IpAcl.c" "$ir/ZektorVerified/Export.c" \
         "$ir/ZektorVerified/Processes/BillingMonth.c" "$ir/ZektorVerified/Processes/PrepayBalance.c" "$ir/ZektorVerified/Processes/BillingDeferrals.c" "$ir/ZektorVerified/Processes/BillingDeferralsMoney.c" "$ir/ZektorVerified/Processes/DatabaseLifecycle.c" "$ir/ZektorVerified/Processes/CopyCleaning.c" "$ir/ZektorVerified/Processes/TrialLifecycle.c" "$ir/ZektorVerified/Processes/MajorUpgrade.c" "$ir/ZektorVerified/Processes/HaSwitchover.c" "$ir/ZektorVerified/Processes/StorageMove.c" "$ir/ZektorVerified/Processes/ServerMove.c"; do
  leanc -c -fPIC -O3 -DLEAN_EXPORTING -o "$obj/$(basename "$c" .c).o" "$c"
done

runtime=(-L"$prefix/lib/lean" -L"$prefix/lib" -lInit -lleanrt -lleancpp -lgmp -luv)
case "$(uname)" in
  Darwin)
    out=native/build/libzektor_verified.dylib
    # leanc stamps objects for macOS 99; the warnings about it are harmless.
    /usr/bin/clang -shared -o "$out" "$obj"/*.o "${runtime[@]}" -lc++ -Wl,-dead_strip 2>&1 \
      | grep -v "was built for newer 'macOS' version" || true
    ;;
  *)
    out=native/build/libzektor_verified.so
    # Lean's static runtime uses local-exec thread-locals, which no shared library may contain, so
    # on Linux the library loads Lean's own shared runtime, copied beside it.
    cc -shared -o "$out" "$obj"/*.o -L"$prefix/lib/lean" -lleanshared -Wl,-rpath,'$ORIGIN' -Wl,--gc-sections
    cp "$prefix"/lib/lean/libleanshared*.so native/build/
    if ldd "$out" | grep "not found"; then exit 1; fi
    ;;
esac
echo "$out"
