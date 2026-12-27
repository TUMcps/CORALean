% run23: the SpaceEx converter, on the small models of experiments/cora-bugs/spaceex (sxModel converts one).
here = fileparts(fileparts(mfilename('fullpath'))); addpath(here); addpath(fullfile(here, 'spaceex'));
f = fullfile(here, 'spaceex'); assignin('base', 'f', f);

% the flat product: x >= 5 and z >= 5 share the label go, so both jump together or none
R('automatonProduct', 'h = sxModel(''same_label'', false); t = h.location(1).transition; out = sprintf(''%d transitions, inside their guards: (5,0) %d, (0,5) %d'', numel(t), contains(t(1).guard, [5;0]), contains(t(end).guard, [0;5]));');
% two local outputs of one component, flat
R('FormalizeBaseComponent', 'sxModel(''order'', false); out = ''no error'';');
% y2 == 2*x & y1 == 3*v: the outputs are (y1, y2)
R('outputMatricesComp2Comp', 'h = sxModel(''order''); out = [''C = '' mat2str(h.components(1).location(1).contDynamics.C)];');
% the inputs u1 of x'' == u1 and u2 of z'' == u2
R('classifyVariablesParallel', 'h = sxModel(''inputs''); out = [''binds '' mat2str(h.bindsInputs{1}) '' and '' mat2str(h.bindsInputs{2})];');
% the labels go and start, both mapped to go
R('applyRenames labels', 'h = sxModel(''labels''); out = [''labels '' char(h.components(1).location(1).transition(1).syncLabel) '' and '' char(h.components(2).location(1).transition(1).syncLabel)];');
% two instances with a local variable w
R('applyRenames local', 'sxModel(''local'', false); out = ''no error'';');
% the invariant y == 2*x & y <= 4
R('eq2set output', 'h = sxModel(''cond''); if isa(h,''hybridAutomaton''), l = h.location(1); else, l = h.components(1).location(1); end, out = [''invariant '' class(l.invariant)];');
% the invariant u <= 1 on the input and the guard x >= 5; no invariant and the guard x >= 5
R('data2ParallelHA input', 'h = sxModel(''uinv''); out = sprintf(''x = 6 in the invariant: %d'', contains(h.location(1).invariant, 6));');
R('data2ParallelHA none', 'h = sxModel(''stay''); out = sprintf(''x = 6 in the invariant: %d'', contains(h.location(1).invariant, 6));');
% the flow x'' <= 1
R('parseAssignment', 'h = sxModel(''rflow''); s = h.location(1).contDynamics; out = sprintf(''A %g, B %g, c %g'', s.A, s.B, s.c);');
% the reset vv := -0.5*v of a component without vv
R('eq2linSysFlat', 'h = sxModel(''typo'', false); r = h.location(1).transition(1).reset; out = [''reset A = '' mat2str(r.A) '', c = '' mat2str(r.c)];');
R('eq2linSys', 'h = sxModel(''typo'', true); r = h.location(1).transition(1).reset; out = [''reset A = '' mat2str(r.A) '', c = '' mat2str(r.c)];');
% a cfg file that ends with its forbidden line, and one that does not (the first specification is empty)
c = 'n = struct(''name'', "x"); [~, s] = parseSpaceExConfig(fullfile(evalin(''base'',''f''),''%s''), n, [], "c", {"l1"}); out = sprintf(''%%d specifications'', numel(s));';
R('parseSpaceExConfig last line', sprintf(c, 'last_line.cfg'));
R('parseSpaceExConfig other', sprintf(c, 'not_last_line.cfg'));
R('parseForbidden', sprintf(c, 'two_lines.cfg'));
% an output folder and a cfg file
R('spaceex2cora', 'd = tempname; mkdir(d); addpath(d); spaceex2cora(fullfile(evalin(''base'',''f''),''stay.xml''), true, [], ''sx_cfg'', d, fullfile(evalin(''base'',''f''),''not_last_line.cfg'')); out = ''no error'';');
% the writer: x := x + [1;0] u with the label go, there and back
w = 'g = polytope([1 0],1); loc = location(''a'', polytope([1 0],1), transition(g, linearReset(eye(2),[1;0],[0;0]), 1, ''go''), linearSys([0 1;0 0],[1;1])); d = tempname; mkdir(d); addpath(d); cora2spaceex(hybridAutomaton(loc), ''sx_w'', d); spaceex2cora(fullfile(d,''sx_w.xml''), true, [], ''sx_back'', d); rehash; h = sx_back(); ';
R('cora2spaceex reset', [w 'r = h.location(1).transition(1).reset; out = [''B = '' mat2str(r.B)];']);
R('cora2spaceex label', [w 'out = [''label "'' char(h.location(1).transition(1).syncLabel) ''"''];']);
R('cora2spaceex invariant', 'd = tempname; mkdir(d); cora2spaceex(hybridAutomaton(location(''a'', fullspace(2), transition(), linearSys(eye(2),[1;0]))), ''sx_f'', d); out = ''no error'';');
