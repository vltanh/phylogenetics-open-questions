#!/usr/bin/env bash
# Compile against an extracted Mesquite release. All runtime writes go to a fresh directory.
set -euo pipefail
: "${MESQUITE_DIR:?Set MESQUITE_DIR to an unmodified Mesquite_Folder}"
: "${1:?Supply an existing directory for build and test artifacts}"
out=$(mktemp -d -p "$(realpath "$1")" mesquite.XXXXXXXX)
echo "Mesquite check directory $out"
src=$(realpath "$MESQUITE_DIR")
test -f "$src/mesquite/Mesquite.class"
test ! -e "$src/mesquite/augistlikelihood"
mkdir "$out"/{modules,tests,home,tmp}
cd "$(dirname "$0")/.."
cp="$src:$src/jars/*"
export TMPDIR="$out/tmp"
unset JDK_JAVA_OPTIONS JAVA_TOOL_OPTIONS
flags=(--release 17 -encoding UTF-8 -Xlint:all -Werror)
javac "${flags[@]}" -cp "$cp" -d "$out/modules" mesquite/augistlikelihood/*/*.java
javac "${flags[@]}" -cp "$out/modules:$cp" -d "$out/tests" checks/*.java
opts=(-Duser.home="$out/home" -Djava.io.tmpdir="$out/tmp" -XX:-UsePerfData)
java "${opts[@]}" -Djava.awt.headless=true -cp "$out/modules:$out/tests:$cp" \
    mesquite.augistlikelihood.CoalescentBlockLikelihood.VerifyMesquite
if [[ ${2:-} == --headless ]]; then exit 0; fi
python3 -B checks/native.py "$out"
m="$out/install"
cp -a --reflink=auto "$src" "$m"
cp -a "$out/modules/mesquite/augistlikelihood" "$m/mesquite/"
export XAUTHORITY="$out/Xauthority"
export DISPLAY=":$((1000 + $$ % 10000))"
touch "$XAUTHORITY"
xauth -f "$XAUTHORITY" add "$DISPLAY" . "$(mcookie)"
Xvfb "$DISPLAY" -auth "$XAUTHORITY" -nolisten tcp -screen 0 1280x960x24 > "$out/display.log" 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true' EXIT
for i in {1..60}; do
    if [[ -S "/tmp/.X11-unix/X${DISPLAY#:}" ]]; then break; fi
    sleep .05
done
kill -0 "$pid"
(
    cd "$m"
    env -i HOME="$out/home" TMPDIR="$out/tmp" LANG=C.UTF-8 PATH="$PATH" DISPLAY="$DISPLAY" XAUTHORITY="$XAUTHORITY" \
        timeout --kill-after=5s 120s java "${opts[@]}" -Dhttp.proxyHost=127.0.0.1 -Dhttp.proxyPort=9 \
        -Dhttps.proxyHost=127.0.0.1 -Dhttps.proxyPort=9 -cp "$m:$m/jars/*:$out/tests" \
        RunMesquite "$out"/fixture*.nex
) >"$out/native.log" 2>&1 || { tail -25 "$out/native.log"; exit 1; }
python3 -B checks/native.py "$out"
